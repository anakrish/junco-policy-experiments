mimalloc::assign_global!();

fn main() -> anyhow::Result<()> {
    vanilla_rego_compare::playback::main::<vanilla_compare_dogwood::Dogwood>()
}
