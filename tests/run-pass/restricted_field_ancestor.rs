mod check {
    mod shape {
        pub(super) mod by_name {
            pub(in super::super) struct Members {
                pub(in super::super) is_on: bool,
            }
        }
        pub(super) use by_name::Members;
    }

    pub fn enabled() -> bool {
        let mut members = shape::Members { is_on: false };
        members.is_on = true;
        members.is_on
    }
}

fn main() {
    assert!(check::enabled());
}
