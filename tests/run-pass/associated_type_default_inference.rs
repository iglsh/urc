trait Reader {
    type Offset: Copy;
}
trait Program<R: Reader<Offset = O>, O: Copy = <R as Reader>::Offset> {}
struct Incomplete<R: Reader<Offset = O>, O: Copy = <R as Reader>::Offset>(R);
impl<R: Reader<Offset = O>, O: Copy> Program<R, O> for Incomplete<R, O> {}
enum Instruction<R: Reader<Offset = O>, O: Copy = <R as Reader>::Offset> {
    Address(u64),
    File(R, O),
}
struct Row;
impl Row {
    fn execute<R: Reader, P: Program<R>>(&mut self, inst: Instruction<R>, _: &mut P) -> u64 {
        match inst {
            Instruction::Address(value) => value,
            Instruction::File(..) => 0,
        }
    }
}
fn read<R: Reader>(mut program: Incomplete<R>) -> u64 {
    Row.execute(Instruction::Address(42), &mut program)
}
struct Input;
impl Reader for Input {
    type Offset = usize;
}
fn main() {
    println!("{}", read(Incomplete(Input)));
}
