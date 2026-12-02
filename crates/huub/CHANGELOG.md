# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [101.0.0](https://github.com/huub-solver/huub/compare/huub-v100.1.0...huub-v101.0.0) - 2026-12-02

### Added

- enable CaDiCaL inprocessing by default
- global difference logic engine
- [**breaking**] clone propagators through `deepclone` instead of `dyn-clone`
- [**breaking**] allow propagators to update their initialization after posting
- [**breaking**] add time-table-edge-finding to the cumulative propagator ([#374](https://github.com/huub-solver/huub/pull/374))
- circuit and subcircuit propagators ([#354](https://github.com/huub-solver/huub/pull/354))
- add size propagation to no_overlap propagator
- support additional decision and domain selection strategies
- bias search using decision variable polarity
- MiniZinc assumption interface for UNSAT core reporting
- update to CaDiCaL version 3.0.0

### Fixed

- handle overflow in IntDivBounds
- *(views)* keep the sign of the offset in a negatively scaled meaning
- advise of (in)equality literals fixed by a domain change
- remove the FlatZinc unification pass
- restrict the element index to the array bounds
- correctly resolve boolean aliases in IntView::resolve_alias
- re-run Tarjan when a domain change spares the matching
- index unique domain Tarjan by decision, not partition position
- consistency between `Nogood` and `Conflict`
- [**breaking**] build explanations in place to stop allocation churn
- repair stale matchings before Tarjan to avoid value-only SCCs
- invalid non-strict no_overlap propagation where size can be zero
- target and source optimization in no_overlap for non-fixed sizes
- evaluate model integer-comparison bool views against their domain
- emit Fixed event when bound tightening collapses a gapped domain
- resolve linear constraints with no terms at posting time
- sound Hall-set explanation for domain-consistent alldifferent ([#350](https://github.com/huub-solver/huub/pull/350))
- mark flatzinc identifier types as non_exhaustive
- avoid bound-notification assertion when fixing an integer variable
- *(flatzinc)* correct non-strict diffn_k constraint identifier name

### Other

- specialize linear `<=` propagators for overflow
- *(docs)* run the mdBook examples as rustdoc doctests
- rewrap comments for the latest nightly rustfmt
- update rangelist, flatzinc-serde, and pindakaas
- keep fixed decisions in the bounds consistent `int_unique` propagator
- simplify solver internals and CLI
- reuse scratch buffers in cumulative and disjunctive propagation
- reformat comment with rust nightly
- resolve cargo clippy issues
- add link to the Huub Discord
- build the reverse map from trace messages
- [**breaking**] reason closures allocate directly on the reason trail
- store eager reasons in a backtrack-truncated trail arena
- bump bon from 3.9.1 to 3.9.3
- add a CLAUDE.md that imports AGENTS.md
- use `--cadical-` prefix for CaDiCaL specific options
- bump rangelist from 0.4.0 to 0.5.0

## [100.1.0](https://github.com/huub-solver/huub/compare/huub-v100.0.0...huub-v100.1.0) - 2026-06-01

### Added

- domain-consistent propagator for IntUnique ([#326](https://github.com/huub-solver/huub/pull/326))

### Fixed

- tighten variable domains when scaling views in `Model::linear`
- upper bound logic in `IntDecision::domain`
- avoid RefCell double-borrow in flatzinc decision unification

## [100.0.0](https://github.com/huub-solver/huub/releases/tag/huub-v100.0.0) - 2026-05-14

This is the first Huub release.
The version number 100 honors Hubertus Dekker, namesake of the solver framework, who would have turned 100 this year.
See [huub.solutions](https://huub.solutions) for documentation and more information.
