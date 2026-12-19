# Alternating Bilinear Maps and Algebraic Invariants

Computational companion to *Alternating Bilinear Maps and Algebraic Invariants of Nilpotent Lie Algebras and Finite p-Groups*, by Farangis Johari and Azam Kaheni.

The notebook implements calculations of algebraic invariants, orbit counts, automorphism orders and Lazard operations for class-two groups of odd prime exponent and their associated Lie algebras. It includes supplementary LieAlgDB comparisons.

## Reproduce the computations

1. Install [GAP](https://www.gap-system.org/) and the packages SmallGrp, HAP, AutPGrp and Polycyclic. LieAlgDB is optional.
2. Ensure `gap` is on PATH, or set `GAP_EXECUTABLE` in the notebook environment.
3. From the repository root, install JupyterLab and launch it:

   ```sh
   python -m pip install -r requirements.txt
   jupyter lab
   ```

4. Open [Class_two_GAP_Master_Resume.ipynb](Class_two_GAP_Master_Resume.ipynb) and execute all cells. The default `MODE = "full"` runs all enabled computations; `MODE = "quick"` checks the environment and `MODE = "selected"` runs specified stages.

Reference environment: Python 3.12.12; GAP 4.16.1; SmallGrp 1.7.0, HAP 1.78, AutPGrp 1.12.0, Polycyclic 2.18, LieAlgDB 2.3.1. The random seed is 1. Package and library versions may affect availability and identifiers.

The notebook includes persistent checkpoints. With `USE_CACHE = True` and `FORCE_RERUN = False`, completed jobs are reused after validation; set `FORCE_RERUN = True` for fresh calculations. The cache and newly generated result folders and ZIPs are ignored by Git. The committed `results/` directory is a separate reference dataset.

## Reference results

No GAP installation is needed to inspect the CSV tables.

| Manuscript table | Dataset |
|---|---|
| 1 — Named groups and Lie algebras | [CSV](results/tables/named_named.csv) |
| 2 — Orbit counts | [CSV](results/tables/orbits_orbits.csv) |
| 3 — Census | [CSV](results/tables/census_census.csv) |
| 4 — Order-2187 representatives | [CSV](results/tables/n7_n7.csv) |
| 5 — Automorphism orders | [CSV](results/tables/aut_lazard_aut_lazard.csv) |
| 6 — Sampled alternating forms | [CSV](results/tables/sampling_sampling.csv) |
| Supplementary LieAlgDB checks | [CSV](results/tables/liealgdb_liealgdb.csv) |

The [summary](results/summary.csv) describes the recorded coverage. The [provenance](results/provenance.json) records software, settings and limitations. The original executed GAP programs and normalized logs are retained under `results/sources/` and `results/logs/`; numbered scope tags in raw records refer to computational identifiers in the recorded source, not necessarily current manuscript numbering.

## Scope

- Named presentations: 16 comparisons; direct isomorphism tests at orders at most 729, matching invariant keys at larger orders.
- Orbit enumeration: 13 parameter triples.
- Census: 24 groups, 22 group-side computations and 17 direct group multiplier computations. SmallGroup(15625,220) and SmallGroup(15625,276) have Lie-side results only.
- Order 2187: nine representatives grouped into six invariant keys, not a complete census; the group multiplier was not independently computed.
- Automorphisms: 22 comparisons; SmallGroup(15625,38) and SmallGroup(15625,124) were omitted.
- Sampling: 180 sampled spaces, zero recorded violations.
- LieAlgDB: 20 supplementary comparisons.

The reference data are assembled from recorded runs. Finite computations do not prove general statements.

## Integrity and citation

Run `python verify_results.py` to check file hashes and consistency of the archived tables and JSON. This verification does not execute GAP. Cite the artifact using [CITATION.cff](CITATION.cff) and the accompanying manuscript.

A software reuse license has not been assigned. Contact the authors for permission to reuse or redistribute the software.
