# AME(4,d) for odd d in Lean

A Lean 4 proof that an absolutely maximally entangled (AME) state of four parties with local
dimension d exists for every odd d. It proves Formal Conjectures' statement
`OpenQuantumProblem35.ame_4_exists_of_odd` (Open Quantum Problem 35, proposed in
[google-deepmind/formal-conjectures#9944](https://github.com/google-deepmind/formal-conjectures/pull/9944))
against Formal Conjectures' own definitions:

```lean
theorem ame_4_exists_of_odd {d : ℕ} (hodd : Odd d) : ExistsAME 4 d
```

The benchmark statement `ame_4_3_exists` is the case d = 3.

The repository follows Palomar's layout: `Challenge.lean` is the short statement to audit,
`Solution.lean` the proved version, and `comparator.json` tells `lake comparator` which
declaration must match.

## The result

A four-party state is AME if every pair of parties, on its own, is maximally mixed. For odd d the
witness is the uniform superposition (amplitude 1/d) over the d² codewords

  (s, t, s + t, s + 2t),  s, t ∈ ℤ/d.

Equivalently, the Latin squares L₁(s,t) = s + t and L₂(s,t) = s + 2t are orthogonal. This is a
classical construction: AME(4,d) states exist for every d ≥ 3 with d ≠ 6 because orthogonal Latin
squares of those orders exist (Goyeneche, Alsina, Latorre, Riera and Życzkowski, Phys. Rev. A 92,
032316 (2015), arXiv:1506.08857; see Rather et al., Phys. Rev. Lett. 128, 080507 (2022),
arXiv:2104.05122, for d = 6). The mathematics is not new; the Lean proof is.

## The statement

`Challenge.lean` copies, verbatim and with Formal Conjectures' names, the definitions of Open
Quantum Problem 35 that the statement uses (from Formal Conjectures at commit `aaebd39f`), and
states `ame_4_exists_of_odd`. One proof step inside the definition `combineFirst` differs: Formal
Conjectures proves `i.1 - m < n - m` by `omega`; here it is `exact Nat.sub_lt_sub_right him i.2`.
Under Lean's module system `omega` leaves a private auxiliary lemma named after the module, so the
two copies could not compare equal in Comparator. It is the same proposition, so the same
function; `audit/Audit.lean` checks this against the original by `rfl`.

## The proof

- `AME4Odd/Defs.lean`: Formal Conjectures' definitions and lemmas for Open Quantum Problem 35,
  copied up to its benchmark statements (attributes removed, Mathlib imported instead of Formal
  Conjectures' library, the same `combineFirst` step as above).
- `AME4Odd/Basic.lean` (independent of the code). `IsMDS S` says that any two distinct positions
  determine a member of `S`, and every pair of values occurs there. `hasMM_of_isMDS` shows that a
  uniform superposition over such a set has maximally mixed reduction on the first two parties,
  via the completion lemma `hasMaximallyMixedFirstReduction_of_completion`. `IsMDS.perm` shows the
  property survives every permutation of the parties, so the 24 permutations in `IsAME` are
  handled by one argument.
- `AME4Odd/Code.lean`. For each of the six unordered pairs of positions, the two values recover
  (s, t). Five pairs need only additive cancellation; the pair (0, 3) needs 2t = 2t′ ⇒ t = t′,
  which is where d odd is used (`dbl_inj`). Existence of a codeword with any prescribed pair of
  values follows from injectivity on the finite set (ℤ/d)² (injective ⇒ surjective).
  Normalisation: d² codewords with amplitude 1/d.
- `AME4Odd/FormalTarget.lean`: the headline `AME4Odd.ame_4_exists_of_odd`, AME(4,3) and AME(4,5)
  as corollaries, and the statement again under Formal Conjectures' name.

There is no `decide` over the dimension: the proof is uniform in d. It uses only `propext`,
`Classical.choice` and `Quot.sound`.

## Building

Requires Lean v4.35.0-rc3 (installed automatically by `elan`) and Mathlib at the commit pinned in
`lakefile.toml`.

```
lake exe cache get
lake build
lake env lean audit/Audit.lean
```

`lake comparator` needs Linux with bubblewrap; it runs in GitHub Actions
(`.github/workflows/ci.yml`) through `scripts/verify-comparator.sh`, from the
[Palomar template](https://github.com/PalomarRegistry/PalomarTemplate).

## How it was made

The Lean code was drafted with Claude (Anthropic) in an interactive session. I chose the problem,
compiled every version myself, and fixed the errors together with the assistant until the build
was clean. The mathematical construction is classical; the formal proof was checked by the Lean
kernel, which reports only the standard axioms. Details are in `formalization.yaml`.

## License

Apache 2.0, see `LICENSE`. The files copied from Formal Conjectures keep their Apache 2.0 header.
