#[path = "../harness/contract.rs"]
mod contract;
#[path = "../harness/subject.rs"]
mod subject;
use subject::Candidate;
#[test]
fn candidate_contract() {
    contract::cohort::<Candidate>();
    contract::collision::<Candidate>();
    contract::churn::<Candidate>();
    contract::regression::<Candidate>();
}
