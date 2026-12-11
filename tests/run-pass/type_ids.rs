use core::any::{Any, TypeId};
unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}

struct First(u32);
struct Second(u32);
struct Generic<T>(T);
trait Marker {}
const U32_ID: TypeId = TypeId::of::<u32>();

fn id_of<T: 'static>(_: &T) -> TypeId {
    TypeId::of::<T>()
}
fn closure_id<T: 'static>() -> TypeId {
    let closure = || core::mem::size_of::<T>();
    id_of(&closure)
}

fn main() {
    assert!(U32_ID == TypeId::of::<u32>());
    type Alias = u32;
    assert!(TypeId::of::<u32>() == TypeId::of::<Alias>());
    assert!(TypeId::of::<u32>() != TypeId::of::<i32>());
    assert!(TypeId::of::<[u8; 3]>() != TypeId::of::<[u8; 4]>());
    assert!(TypeId::of::<First>() != TypeId::of::<Second>());
    assert!(TypeId::of::<Generic<u8>>() != TypeId::of::<Generic<u16>>());
    assert!(TypeId::of::<&u32>() != TypeId::of::<&mut u32>());
    assert!(TypeId::of::<fn(u32)>() != TypeId::of::<unsafe fn(u32)>());
    assert!(TypeId::of::<str>() != TypeId::of::<[u8]>());
    assert!(TypeId::of::<dyn Marker + Send + Sync>() == TypeId::of::<dyn Marker + Sync + Send>());
    let first = {
        struct Same;
        TypeId::of::<Same>()
    };
    let second = {
        struct Same;
        TypeId::of::<Same>()
    };
    assert!(first != second);
    let a = || 1;
    let b = || 1;
    assert!(id_of(&a) != id_of(&b));
    assert!(closure_id::<u8>() != closure_id::<u16>());
    assert!(closure_id::<u8>() == closure_id::<u8>());
    let value = 7u32;
    let object: &dyn Any = &value;
    assert!(object.is::<u32>() && !object.is::<u64>());
    unsafe {
        puts(b"type ids passed\0".as_ptr());
    }
}
