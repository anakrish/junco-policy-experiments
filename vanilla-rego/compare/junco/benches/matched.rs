use criterion::{criterion_group, criterion_main};
use vanilla_compare_junco::Junco;
use vanilla_rego_compare::bench;

criterion_group! {
    name = benches;
    config = bench::configuration();
    targets = bench::run::<Junco>
}
criterion_main!(benches);
