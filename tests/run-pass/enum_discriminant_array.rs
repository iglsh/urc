#[repr(i8)]
enum Section {
    _First = -3,
    Negative,
    _Marker = 10,
    Tag,
}
const LENGTH: usize = Section::Tag as usize + 1;
const SIGNED: i64 = Section::Negative as i64;
fn main() {
    let sections: Box<[Option<usize>; LENGTH]> = Default::default();
    println!("{} {SIGNED}", sections.len());
}
