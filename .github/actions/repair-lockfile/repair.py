"""Validate Cargo.lock and persist repairs with optimistic GitHub API updates."""
import base64
import json
import os
from pathlib import Path
import subprocess
import urllib.error
import urllib.parse
import urllib.request


def api(method, path, data=None):
    request = urllib.request.Request(
        os.environ['GITHUB_API_URL'] + path,
        data=json.dumps(data).encode() if data is not None else None,
        headers={'Authorization': 'Bearer ' + os.environ['LOCKFILE_TOKEN'],
                 'Accept': 'application/vnd.github+json',
                 'Content-Type': 'application/json'},
        method=method,
    )
    with urllib.request.urlopen(request) as response:
        return json.load(response)


def optional_get(path):
    try:
        return api('GET', path)
    except urllib.error.HTTPError as error:
        if error.code == 404:
            return None
        raise


def cargo(*args):
    return subprocess.run(['cargo', *args], stdout=subprocess.DEVNULL).returncode


def main():
    if cargo('metadata', '--locked', '--format-version', '1') == 0:
        print('Cargo.lock is valid.')
        return
    lock = Path('Cargo.lock')
    original = lock.read_bytes() if lock.exists() else None
    print('Regenerating Cargo.lock after locked dependency resolution failed.', flush=True)
    lock.unlink(missing_ok=True)
    if cargo('generate-lockfile') or cargo('metadata', '--locked', '--format-version', '1'):
        if original is not None:
            lock.write_bytes(original)
        raise RuntimeError('Cargo.lock regeneration failed; dependency errors remain visible.')
    repaired = lock.read_bytes()
    if repaired == original:
        print('Dependency resolution recovered without changing Cargo.lock.')
        return

    event = json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_text())
    repo = os.environ['GITHUB_REPOSITORY']
    source_sha = os.environ['GITHUB_SHA']
    tag = os.environ['GITHUB_REF_TYPE'] == 'tag'
    if 'pull_request' in event:
        source_sha = event['pull_request']['head']['sha']
        repo = event['pull_request']['head']['repo']['full_name']
        branch = event['pull_request']['head']['ref']
    elif tag:
        branch = 'iglbot/cargo-lock-' + os.environ['GITHUB_SHA']
    else:
        branch = os.environ['GITHUB_REF_NAME']
    prefix = '/repos/' + repo
    needs_pr = tag
    base_branch = None if tag else branch

    def ensure_repair_branch():
        repair_branch = 'iglbot/cargo-lock-' + source_sha
        ref_path = prefix + '/git/ref/heads/' + urllib.parse.quote(repair_branch, safe='')
        if optional_get(ref_path) is None:
            try:
                api('POST', prefix + '/git/refs', {'ref': 'refs/heads/' + repair_branch,
                                                  'sha': source_sha})
            except urllib.error.HTTPError as error:
                if error.code != 422 or optional_get(ref_path) is None:
                    raise
        return repair_branch

    if tag:
        branch = ensure_repair_branch()

    path = prefix + '/contents/Cargo.lock'
    identity = {'name': 'iglbot', 'email': 'iglbot@byjonas.dev'}
    for attempt in range(5):
        query = '?ref=' + urllib.parse.quote(branch, safe='')
        comparison = api('GET', prefix + '/compare/' + source_sha +
                         '...' + urllib.parse.quote(branch, safe=''))
        if comparison['status'] in ('behind', 'diverged') or any(
            item['filename'].endswith('Cargo.toml') or item['filename'].startswith('.cargo/')
            for item in comparison['files']
        ):
            raise RuntimeError('Dependency manifests changed on the branch; rerun the workflow.')
        current = optional_get(path + query)
        content = base64.b64decode(current['content']) if current else None
        if content == repaired:
            print('The branch already contains this Cargo.lock repair.')
            break
        if content != original:
            raise RuntimeError('Cargo.lock changed concurrently; rerun against the latest branch.')
        data = {'message': 'chore: regenerate Cargo.lock', 'branch': branch,
                'content': base64.b64encode(repaired).decode(),
                'author': identity, 'committer': identity}
        if current:
            data['sha'] = current['sha']
        try:
            result = api('PUT', path, data)
            print('Committed Cargo.lock repair: ' + result['commit']['html_url'])
            break
        except urllib.error.HTTPError as error:
            if error.code in (403, 422) and not needs_pr and attempt < 4:
                print('Direct update rejected; committing the repair on a pull-request branch.')
                branch = ensure_repair_branch()
                needs_pr = True
            elif error.code != 409 or attempt == 4:
                raise
    if needs_pr:
        owner = repo.split('/')[0]
        pulls = api('GET', prefix + '/pulls?state=open&head=' +
                    urllib.parse.quote(owner + ':' + branch, safe=''))
        if not pulls:
            base = base_branch or api('GET', prefix)['default_branch']
            try:
                pull = api('POST', prefix + '/pulls', {
                    'title': 'chore: regenerate Cargo.lock', 'head': branch, 'base': base,
                    'body': 'Regenerate Cargo.lock after locked dependency resolution failed.'})
                print('Opened lockfile repair PR: ' + pull['html_url'])
            except urllib.error.HTTPError as error:
                if error.code != 422 or not api('GET', prefix + '/pulls?state=open&head=' +
                        urllib.parse.quote(owner + ':' + branch, safe='')):
                    raise


if __name__ == '__main__':
    try:
        main()
    except urllib.error.HTTPError as error:
        if error.code in (401, 403):
            raise SystemExit('Cannot persist Cargo.lock repair: configure IGLBOT_TOKEN with '
                             'contents and pull-request write access to the source repository. '
                             'Fork PR workflows do not receive repository secrets.') from error
        raise
