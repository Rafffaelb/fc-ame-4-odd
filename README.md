# AME(4,d) for odd d in Lean

A Lean 4 proof that an absolutely maximally entangled (AME) state of four parties with local
dimension d exists for every odd d. It is stated and proved against the definitions of Open
Quantum Problem 35 in Google DeepMind's
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures), so
`AME4Odd.ame_4_exists_of_odd` is literally

```lean
theorem ame_4_exists_of_odd {d : ℕ} (hodd : Odd d) : OpenQuantumProblem35.ExistsAME 4 d
```

The benchmark statement `ame_4_3_exists` is the case d = 3.

## The result

A four-party state is AME if every pair of parties, on its own, is maximally mixed. For odd d the
witness is the uniform superposition (amplitude 1/d) over the d² codewords

  (s, t, s + t, s + 2t),  s, t ∈ ℤ/d.

Equivalently, the Latin squares L₁(s,t) = s + t and L₂(s,t) = s + 2t are orthogonal. This is a
classical construction: AME(4,d) states exist for every d ≥ 3 with d ≠ 6 because orthogonal Latin
squares of those orders exist (see Goyeneche, Alsina, Latorre, Riera and Życzkowski, Phys. Rev. A 92,
032316 (2015), arXiv:1506.08857, and Rather et al., Phys. Rev. Lett. 128, 080507 (2022),
arXiv:2104.05122, for d = 6). The mathematics is not new; the Lean proof is.

## The proof

- `AME4Odd/Basic.lean` (independent of the code). `IsMDS S` says that any two distinct positions
  determine a member of `S`, and every pair of values occurs there. `hasMM_of_isMDS` shows that a
  uniform superposition over such a set has maximally mixed reduction on the first two parties,
  via the completion lemma `hasMaximallyMixedFirstReduction_of_completion` of Formal Conjectures.
  `IsMDS.perm` shows the property survives every permutation of the parties, so the 24
  permutations in `IsAME` are handled by one argument.
- `AME4Odd/Code.lean`. For each of the six unordered pairs of positions, the two values recover
  (s, t). Five pairs need only additive cancellation; the pair (0, 3) needs 2t = 2t′ ⇒ t = t′,
  which is where d odd is used (`dbl_inj`). Existence of a codeword with any prescribed pair of
  values follows from injectivity on the finite set (ℤ/d)² (injective ⇒ surjective).
  Normalisation: d² codewords with amplitude 1/d.
- `AME4Odd/FormalTarget.lean` states `ame_4_exists_of_odd`, and `ame_4_3_exists`,
  `ame_4_5_exists` as corollaries.

There is no `decide` over the dimension: the proof is uniform in d. It uses only `propext`,
`Classical.choice` and `Quot.sound`.

## Building

Requires Lean v4.33.1 (installed automatically by `elan`) and depends on Formal Conjectures at the
commit pinned in `lakefile.toml`.

```
lake exe cache get
lake build
lake env lean Audit.lean
```

`Audit.lean` checks that the statement is the Formal Conjectures proposition and prints the axioms.

## How it was made

The Lean code was drafted with Claude (Anthropic) in an interactive session. I chose the problem,
compiled every version myself against the pinned Formal Conjectures commit, and fixed the errors
together with the assistant until the build was clean. The mathematical construction (the code
(s, t, s + t, s + 2t) and its MDS property) is classical; the formal proof was checked by the Lean
kernel, which reports only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## License

Apache 2.0, see `LICENSE`.
