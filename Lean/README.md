# The strict Holroyd–Talbot theorem for spiders in Lean 4

**Qingyong Liu** · [ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X) · [Paper and proof](https://doi.org/10.5281/zenodo.25373264) · [中文说明](README.zh.md)

## What is proved

An intersecting family of independent sets of the same size can meet pairwise without having a common vertex. The strict part of the Holroyd–Talbot conjecture asks when *maximum size* rules out such families. This development proves that implication for every spider, including paths, with no bound on the number or the lengths of its arms.

Identify one endpoint of each of $m \ge 1$ paths of positive integral lengths. Let $\mu$ be the smallest cardinality of an inclusion-maximal independent set. Take a positive integer $r$ with $2r<\mu$. A preferred leaf ends a shortest odd arm when there is an odd arm, or a longest even arm otherwise. Ties are allowed.

[Challenge.lean](Challenge.lean) gives the statement independently of the proof. [Solution.lean](Solution.lean) proves both declarations in the namespace `General.Palomar`.

| Declaration | Meaning |
| --- | --- |
| `strictSpiderConclusion` | Fix **any** preferred leaf $u$. Every intersecting family of independent $r$-sets has size at most the number of independent $r$-sets containing $u$. Equality holds exactly when the family consists of all independent $r$-sets containing some vertex $v$ whose star has the same size as the star at $u$. |
| `strictSpiderTheorem` | Under the same hypotheses on the graph, rank and family, there exists a preferred arm for which this bound and classification hold. The proof first obtains a preferred arm and then invokes the preceding declaration. |

Applying the bound to each star identifies the preferred star size with the maximum star size in Theorem 1 of the [first edition](https://doi.org/10.5281/zenodo.25365550). The equality center can be any maximizing vertex. This makes no assertion about equality at $2r=\mu$.

## How to read the formal statement

- `Vertex` is the center together with positions indexed from zero on each arm. Position zero is next to the center. A vertex set is a Boolean function, and a family is a predicate on these functions. `familyCard` sums indicators over an explicit enumeration. The lemmas `sets_eq` and `familyCard_eq` in the solution identify this count with the graph model's enumeration.
- `InStrictRange` requires $2r<|D|$ for **every** maximal independent set $D$. See [the minimum-size equivalence](General/StrictBridge.lean). The formal pairwise intersection predicate also compares a set with itself. Positive rank makes this equivalent to requiring only distinct pairs.
- The [non-strict spider development](https://github.com/thriller1982/holroyd-talbot-general-spiders/tree/6e6889ce6a290168063dd40d925bbaa177a47998), previously [registered at Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-12-09-000048-v1.json), supplies the graph model, counting machinery and preferred-leaf size bound. The sources are included, with attribution. The strict proof adds the equality argument. The paper derives the bound within its own proof.
- Rank one and [rank two](General/StrictRankTwo.lean) are handled separately. The higher-rank argument uses the [uniform estimate](General/StrictUniformLemma.lean), [polynomial certificates](General/StrictUniformSigns.lean), [conditional comparison](General/StrictFullTransfer.lean) and [actual trace law](General/StrictAmbientLaw.lean). In the all-even case one pass over the trace targets suffices because earlier stability persists. The branches for [all even arms](General/StrictFinalEven.lean) and [at least one odd arm](General/StrictFinalOdd.lean) recover a common vertex via [reverse shifts](General/StrictReverseShift.lean).
- [The table generator](tools/generate_uniform_tables.py) supplies candidate data. Lean checks the identities and signs. No external program is taken as an axiom.

## Reproduce the proof

Install [Elan](https://lean-lang.org/install/) and run from this directory. The toolchain is Lean 4.37.0. The [manifest](lake-manifest.json) pins Mathlib to `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` and lists the other dependencies.

```sh
lean --version
lake exe cache get
lake build Solution StrictStage Challenge
lake env lean -DwarningAsError=true Solution.lean
```

The two intentional `sorry` terms are confined to the challenge statements. The solution does not import the challenge. Inspect the final two `#print axioms` reports for `propext`, `Classical.choice` and `Quot.sound`. The [Comparator configuration](comparator.json) compares exactly those two strict theorems. With Comparator and the required Linux sandbox available, run `bash scripts/verify-comparator.sh`. The [workflow](../.github/workflows/verify.yml) runs a separate build and Palomar's full mechanical preflight. Preflight alone does not register a result.

## Authorship and scope of review

Qingyong Liu is the author and responsible maintainer. OpenAI ChatGPT/Codex assisted extensively with the mathematics, formalization, certificate generation, internal checks and writing. No external peer review or independent human verification is claimed. The project makes no priority claim. See [formalization.yaml](formalization.yaml) for sources and scope. The Lean project is distributed under [MIT](LICENSE). The accompanying paper is [CC BY 4.0](../docs/paper-rights.md).
