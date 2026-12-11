#![allow(redundant_semicolons)]

macro_rules! run_statements {
    ($($statement:stmt)*) => {{
        $($statement)*;
    }};
}

macro_rules! count_statements {
    ($($statement:stmt)*) => {
        0 $(+ { let _ = stringify!($statement); 1 })*
    };
}

fn main() {
    // The semicolon after each expression is a separate empty statement.
    assert_eq!(count_statements!(1; 2;;), 5);
    let mut counter = 0;
    run_statements! {
        let amount = 2;
        counter += amount;
        if counter == 2 { counter += 3; }
        ;
    }
    assert_eq!(counter, 5);
}
