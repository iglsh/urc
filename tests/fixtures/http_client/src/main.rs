use std::time::Duration;

fn main() {
    let base = std::env::args().nth(1).unwrap();
    let config = ureq::Agent::config_builder()
        .timeout_global(Some(Duration::from_secs(5)))
        .build();
    let agent: ureq::Agent = config.into();
    for path in ["plain", "chunked", "redirect"] {
        let mut response = agent.get(format!("{base}/{path}")).call().unwrap();
        assert_eq!(response.status().as_u16(), 200);
        assert_eq!(
            response.body_mut().read_to_string().unwrap(),
            "hello from host"
        );
    }
    let mut response = agent
        .post(format!("{base}/echo"))
        .send("request body")
        .unwrap();
    assert_eq!(response.status().as_u16(), 200);
    assert_eq!(
        response.body_mut().read_to_string().unwrap(),
        "request body"
    );
    println!("ureq HTTP ok");
}
