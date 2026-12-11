trait Layer<S> {
    type Service;
    fn layer(&self, service: S) -> Self::Service;
}
impl<S, L16> Layer<S> for (L16,)
where
    L16: Layer<S>,
{
    type Service = L16::Service;
    fn layer(&self, service: S) -> Self::Service {
        self.0.layer(service)
    }
}
impl<S, L15, L16> Layer<S> for (L15, L16,)
where
    L15: Layer<L16::Service>,
    L16: Layer<S>,
{
    type Service = L15::Service;
    fn layer(&self, service: S) -> Self::Service {
        self.0.layer((&self.1,).layer(service))
    }
}
impl<S, L14, L15, L16> Layer<S> for (L14, L15, L16,)
where
    L14: Layer<L15::Service>,
    L15: Layer<L16::Service>,
    L16: Layer<S>,
{
    type Service = L14::Service;
    fn layer(&self, service: S) -> Self::Service {
        self.0.layer((&self.1, &self.2,).layer(service))
    }
}
impl<S, L13, L14, L15, L16> Layer<S> for (L13, L14, L15, L16,)
where
    L13: Layer<L14::Service>,
    L14: Layer<L15::Service>,
    L15: Layer<L16::Service>,
    L16: Layer<S>,
{
    type Service = L13::Service;
    fn layer(&self, service: S) -> Self::Service {
        self.0.layer((&self.1, &self.2, &self.3,).layer(service))
    }
}
impl<S, L12, L13, L14, L15, L16> Layer<S> for (L12, L13, L14, L15, L16,)
where
    L12: Layer<L13::Service>,
    L13: Layer<L14::Service>,
    L14: Layer<L15::Service>,
    L15: Layer<L16::Service>,
    L16: Layer<S>,
{
    type Service = L12::Service;
    fn layer(&self, service: S) -> Self::Service {
        self.0.layer((&self.1, &self.2, &self.3, &self.4,).layer(service))
    }
}
impl<S, L11, L12, L13, L14, L15, L16> Layer<S> for (L11, L12, L13, L14, L15, L16,)
where
    L11: Layer<L12::Service>,
    L12: Layer<L13::Service>,
    L13: Layer<L14::Service>,
    L14: Layer<L15::Service>,
    L15: Layer<L16::Service>,
    L16: Layer<S>,
{
    type Service = L11::Service;
    fn layer(&self, service: S) -> Self::Service {
        self.0.layer((&self.1, &self.2, &self.3, &self.4, &self.5,).layer(service))
    }
}
impl<S, L10, L11, L12, L13, L14, L15, L16> Layer<S> for (L10, L11, L12, L13, L14, L15, L16,)
where
    L10: Layer<L11::Service>,
    L11: Layer<L12::Service>,
    L12: Layer<L13::Service>,
    L13: Layer<L14::Service>,
    L14: Layer<L15::Service>,
    L15: Layer<L16::Service>,
    L16: Layer<S>,
{
    type Service = L10::Service;
    fn layer(&self, service: S) -> Self::Service {
        self.0.layer((&self.1, &self.2, &self.3, &self.4, &self.5, &self.6,).layer(service))
    }
}
impl<S, L9, L10, L11, L12, L13, L14, L15, L16> Layer<S> for (L9, L10, L11, L12, L13, L14, L15, L16,)
where
    L9: Layer<L10::Service>,
    L10: Layer<L11::Service>,
    L11: Layer<L12::Service>,
    L12: Layer<L13::Service>,
    L13: Layer<L14::Service>,
    L14: Layer<L15::Service>,
    L15: Layer<L16::Service>,
    L16: Layer<S>,
{
    type Service = L9::Service;
    fn layer(&self, service: S) -> Self::Service {
        self.0.layer((&self.1, &self.2, &self.3, &self.4, &self.5, &self.6, &self.7,).layer(service))
    }
}
impl<S, L8, L9, L10, L11, L12, L13, L14, L15, L16> Layer<S> for (L8, L9, L10, L11, L12, L13, L14, L15, L16,)
where
    L8: Layer<L9::Service>,
    L9: Layer<L10::Service>,
    L10: Layer<L11::Service>,
    L11: Layer<L12::Service>,
    L12: Layer<L13::Service>,
    L13: Layer<L14::Service>,
    L14: Layer<L15::Service>,
    L15: Layer<L16::Service>,
    L16: Layer<S>,
{
    type Service = L8::Service;
    fn layer(&self, service: S) -> Self::Service {
        self.0.layer((&self.1, &self.2, &self.3, &self.4, &self.5, &self.6, &self.7, &self.8,).layer(service))
    }
}
impl<S, L7, L8, L9, L10, L11, L12, L13, L14, L15, L16> Layer<S> for (L7, L8, L9, L10, L11, L12, L13, L14, L15, L16,)
where
    L7: Layer<L8::Service>,
    L8: Layer<L9::Service>,
    L9: Layer<L10::Service>,
    L10: Layer<L11::Service>,
    L11: Layer<L12::Service>,
    L12: Layer<L13::Service>,
    L13: Layer<L14::Service>,
    L14: Layer<L15::Service>,
    L15: Layer<L16::Service>,
    L16: Layer<S>,
{
    type Service = L7::Service;
    fn layer(&self, service: S) -> Self::Service {
        self.0.layer((&self.1, &self.2, &self.3, &self.4, &self.5, &self.6, &self.7, &self.8, &self.9,).layer(service))
    }
}
impl<S, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15, L16> Layer<S> for (L6, L7, L8, L9, L10, L11, L12, L13, L14, L15, L16,)
where
    L6: Layer<L7::Service>,
    L7: Layer<L8::Service>,
    L8: Layer<L9::Service>,
    L9: Layer<L10::Service>,
    L10: Layer<L11::Service>,
    L11: Layer<L12::Service>,
    L12: Layer<L13::Service>,
    L13: Layer<L14::Service>,
    L14: Layer<L15::Service>,
    L15: Layer<L16::Service>,
    L16: Layer<S>,
{
    type Service = L6::Service;
    fn layer(&self, service: S) -> Self::Service {
        self.0.layer((&self.1, &self.2, &self.3, &self.4, &self.5, &self.6, &self.7, &self.8, &self.9, &self.10,).layer(service))
    }
}
impl<S, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15, L16> Layer<S> for (L5, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15, L16,)
where
    L5: Layer<L6::Service>,
    L6: Layer<L7::Service>,
    L7: Layer<L8::Service>,
    L8: Layer<L9::Service>,
    L9: Layer<L10::Service>,
    L10: Layer<L11::Service>,
    L11: Layer<L12::Service>,
    L12: Layer<L13::Service>,
    L13: Layer<L14::Service>,
    L14: Layer<L15::Service>,
    L15: Layer<L16::Service>,
    L16: Layer<S>,
{
    type Service = L5::Service;
    fn layer(&self, service: S) -> Self::Service {
        self.0.layer((&self.1, &self.2, &self.3, &self.4, &self.5, &self.6, &self.7, &self.8, &self.9, &self.10, &self.11,).layer(service))
    }
}
impl<S, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15, L16> Layer<S> for (L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15, L16,)
where
    L4: Layer<L5::Service>,
    L5: Layer<L6::Service>,
    L6: Layer<L7::Service>,
    L7: Layer<L8::Service>,
    L8: Layer<L9::Service>,
    L9: Layer<L10::Service>,
    L10: Layer<L11::Service>,
    L11: Layer<L12::Service>,
    L12: Layer<L13::Service>,
    L13: Layer<L14::Service>,
    L14: Layer<L15::Service>,
    L15: Layer<L16::Service>,
    L16: Layer<S>,
{
    type Service = L4::Service;
    fn layer(&self, service: S) -> Self::Service {
        self.0.layer((&self.1, &self.2, &self.3, &self.4, &self.5, &self.6, &self.7, &self.8, &self.9, &self.10, &self.11, &self.12,).layer(service))
    }
}
impl<S, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15, L16> Layer<S> for (L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15, L16,)
where
    L3: Layer<L4::Service>,
    L4: Layer<L5::Service>,
    L5: Layer<L6::Service>,
    L6: Layer<L7::Service>,
    L7: Layer<L8::Service>,
    L8: Layer<L9::Service>,
    L9: Layer<L10::Service>,
    L10: Layer<L11::Service>,
    L11: Layer<L12::Service>,
    L12: Layer<L13::Service>,
    L13: Layer<L14::Service>,
    L14: Layer<L15::Service>,
    L15: Layer<L16::Service>,
    L16: Layer<S>,
{
    type Service = L3::Service;
    fn layer(&self, service: S) -> Self::Service {
        self.0.layer((&self.1, &self.2, &self.3, &self.4, &self.5, &self.6, &self.7, &self.8, &self.9, &self.10, &self.11, &self.12, &self.13,).layer(service))
    }
}
impl<S, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15, L16> Layer<S> for (L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15, L16,)
where
    L2: Layer<L3::Service>,
    L3: Layer<L4::Service>,
    L4: Layer<L5::Service>,
    L5: Layer<L6::Service>,
    L6: Layer<L7::Service>,
    L7: Layer<L8::Service>,
    L8: Layer<L9::Service>,
    L9: Layer<L10::Service>,
    L10: Layer<L11::Service>,
    L11: Layer<L12::Service>,
    L12: Layer<L13::Service>,
    L13: Layer<L14::Service>,
    L14: Layer<L15::Service>,
    L15: Layer<L16::Service>,
    L16: Layer<S>,
{
    type Service = L2::Service;
    fn layer(&self, service: S) -> Self::Service {
        self.0.layer((&self.1, &self.2, &self.3, &self.4, &self.5, &self.6, &self.7, &self.8, &self.9, &self.10, &self.11, &self.12, &self.13, &self.14,).layer(service))
    }
}
impl<S, L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15, L16> Layer<S> for (L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15, L16,)
where
    L1: Layer<L2::Service>,
    L2: Layer<L3::Service>,
    L3: Layer<L4::Service>,
    L4: Layer<L5::Service>,
    L5: Layer<L6::Service>,
    L6: Layer<L7::Service>,
    L7: Layer<L8::Service>,
    L8: Layer<L9::Service>,
    L9: Layer<L10::Service>,
    L10: Layer<L11::Service>,
    L11: Layer<L12::Service>,
    L12: Layer<L13::Service>,
    L13: Layer<L14::Service>,
    L14: Layer<L15::Service>,
    L15: Layer<L16::Service>,
    L16: Layer<S>,
{
    type Service = L1::Service;
    fn layer(&self, service: S) -> Self::Service {
        self.0.layer((&self.1, &self.2, &self.3, &self.4, &self.5, &self.6, &self.7, &self.8, &self.9, &self.10, &self.11, &self.12, &self.13, &self.14, &self.15,).layer(service))
    }
}
impl<S, L: Layer<S>> Layer<S> for &L {
    type Service = L::Service;
    fn layer(&self, service: S) -> Self::Service { (**self).layer(service) }
}
fn main() {}
