use criterion::{criterion_group, criterion_main};
use vanilla_compare_rego::Rego;
use vanilla_rego_compare::bench;

criterion_group! {
    name = benches;
    config = bench::configuration();
    targets = bench::run::<Rego>
}
criterion_main!(benches);
