module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Godard and Lucas Reis,
   "Graphs from quadratic forms and vector spaces over finite fields", arXiv:2605.21866 (v1),
   https://arxiv.org/abs/2605.21866v1. Original paper copyright (c) 2026 Jean Godard and Lucas Reis,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import PaperLib.NumberTheory.GaussSum.TraceExponentialSum

import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierBound
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.NumberTheory.GaussSum.Basic

/-!
# Character Sums and Square Preimages on Finite-Field Subspaces

For a finite extension `E / F` of finite fields and an `F`-vector subspace `V : Submodule F E`,
this module develops the square-preimage counts, trace-dual subspace indicator identities, and
additive/multiplicative character-sum estimates underlying the structural and spectral analysis of
quadratic subspace graphs:

1. **Square preimages on affine cosets (`sqPreimage`, `sqPreimageCard`)**: for `u : E` and
   `V : Submodule F E`, `sqPreimage u V = {z : E | z ^ 2 - u ∈ V}` counts the elements `z ∈ E`
   with `z ^ 2 ∈ u + V`, satisfying `1 ≤ sqPreimageCard 0 V`,
   `sqPreimageCard u V ≤ 2 * Fintype.card V`, `sqPreimageCard 0 V = 1` iff `0` is the sole square
   in `V` (in odd characteristic), and `sqPreimageCard 0 V = Fintype.card V` whenever
   `ringChar E ≠ 2` and `Module.finrank F E` is odd (`sqPreimageCard_zero_eq_card_of_odd`).
2. **Trace-dual subspaces and additive-character subspace indicators (`traceDualSubmodule`)**:
   using the nondegeneracy of `Algebra.traceForm F E`, `traceDualSubmodule V` has dimension
   `Module.finrank F E - Module.finrank F V`, cardinality
   `(Fintype.card F) ^ (Module.finrank F E - Module.finrank F V)`, satisfies double-orthogonality
   `traceDualSubmodule (traceDualSubmodule V) = V`, yields the Poisson/Fourier indicator identity
   for `V` (`sum_traceAddChar_traceDualSubmodule`, `exists_indicator_subspace`), and implies the
   existence of nontrivial annihilating additive characters on proper additive subgroups and proper
   subspaces (`exists_nontrivial_addChar_addSubgroup_eq_one_of_ne_top`,
   `exists_nontrivial_addChar_submodule_eq_one_of_ne_top`).
3. **Multiplicative character sums over affine subspaces and coset square counts**: via Gauss-sum
   Fourier inversion, every nontrivial multiplicative character `χ : MulChar E ℂ` satisfies
   `‖∑ v : V, χ (y + v.1)‖ ≤ (|E| - |V|) / √|E| ≤ √|E|`
   (`norm_sum_mulChar_translate_le_sub_div_sqrt`, `norm_sum_mulChar_translate_le`). Specializing
   to the quadratic character yields nonzero squares in `y + V` whenever `√|E| < |V|`
   (`exists_ne_zero_isSquare_translate_of_sqrt_lt_card`) and the uniform coset square-preimage
   estimate `|sqPreimageCard u V - |V|| ≤ √|E|` (`abs_sqPreimageCard_sub_card_le_sqrt`).
4. **Bilinear quadratic exponential sums and univariate Weil bound**: Cauchy–Schwarz double-sum
   orthogonality bounds `‖∑ x ∈ A, ∑ y ∈ B, ψ (x ^ 2 + b * x * y + y ^ 2)‖ ≤ √(|E| * |A| * |B|)`
   for `b ≠ 0` and `ψ ≠ 1` (`norm_sum_addChar_quadParam_le`), and the Bombieri–Weil curve bound on
   `RatFunc F` yields `‖∑ x : F, ψ (f.eval x)‖ ≤ (f.natDegree - 1) * √|F|` whenever
   `1 ≤ f.natDegree` and `Nat.Coprime f.natDegree (Fintype.card F)` (`norm_sum_addChar_eval_le`).

## Main declarations

- `QuadraticSubspaceGraph.sqPreimage`, `QuadraticSubspaceGraph.sqPreimageCard`: finset and
  cardinality `N(u, V)` of elements `z ∈ E` with `z ^ 2 - u ∈ V`.
- `QuadraticSubspaceGraph.sqPreimageCard_zero_pos`,
  `QuadraticSubspaceGraph.sqPreimageCard_le_two_mul_card`,
  `QuadraticSubspaceGraph.sqPreimageCard_zero_eq_one_iff`: basic bounds and the trivial-square
  characterization for `N(0, V)`.
- `QuadraticSubspaceGraph.sqPreimageCard_zero_eq_card_of_odd`: `N(0, V) = |V|` in odd
  characteristic when `[E : F]` is odd.
- `QuadraticSubspaceGraph.traceDualSubmodule`,
  `QuadraticSubspaceGraph.finrank_traceDualSubmodule`,
  `QuadraticSubspaceGraph.card_traceDualSubmodule`,
  `QuadraticSubspaceGraph.card_mul_card_traceDualSubmodule`,
  `QuadraticSubspaceGraph.traceDualSubmodule_traceDualSubmodule`: trace-orthogonal dual subspace
  and its dimension, cardinality, and involution laws.
- `QuadraticSubspaceGraph.sum_traceAddChar_traceDualSubmodule`,
  `QuadraticSubspaceGraph.exists_indicator_subspace`: additive-character indicator sum for `V` over
  `traceDualSubmodule V`.
- `QuadraticSubspaceGraph.exists_nontrivial_addChar_addSubgroup_eq_one_of_ne_top`,
  `QuadraticSubspaceGraph.exists_nontrivial_addChar_submodule_eq_one_of_ne_top`: existence of a
  nontrivial additive character trivial on a proper additive subgroup or subspace.
- `QuadraticSubspaceGraph.norm_sum_mulChar_translate_le_sub_div_sqrt`,
  `QuadraticSubspaceGraph.norm_sum_mulChar_translate_le`,
  `QuadraticSubspaceGraph.exists_ne_zero_isSquare_translate_of_sqrt_lt_card`,
  `QuadraticSubspaceGraph.abs_sqPreimageCard_sub_card_le_sqrt`: affine-subspace multiplicative
  character sum bounds, existence of nonzero squares in large affine cosets, and the square-preimage
  deviation bound.
- `QuadraticSubspaceGraph.norm_sum_addChar_quadParam_le`: bilinear additive character sum bound for
  `X ^ 2 + b * X * Y + Y ^ 2` (`b ≠ 0`).
- `QuadraticSubspaceGraph.norm_sum_addChar_eval_le`: Weil bound for univariate polynomial additive
  character sums of degree coprime to `|F|`.

## Source correspondence

Corresponds to `godard-reis.tex` (`arXiv:2605.21866v1`, Section 2,
together with the notation `N(u, V)` of Theorem 1.3 and the quadratic-character coset count
of Section 4.2):
- Theorem 1.3 (notation `N(u, V)`, `lines 123–141`, and Section 4.2 `lines 327–330`):
  `sqPreimage`, `sqPreimageCard`, `sqPreimageCard_zero_pos`, `sqPreimageCard_le_two_mul_card`,
  `sqPreimageCard_zero_eq_one_iff`, `abs_sqPreimageCard_sub_card_le_sqrt`.
- Lemma 2.1 (`lines 182–184`): `sqPreimageCard_zero_eq_card_of_odd`.
- Remark 2.2 (`lines 204–206`): `exists_nontrivial_addChar_addSubgroup_eq_one_of_ne_top`,
  `exists_nontrivial_addChar_submodule_eq_one_of_ne_top`.
- Lemma 2.3 (`lines 210–213`): `traceDualSubmodule`, `finrank_traceDualSubmodule`,
  `card_traceDualSubmodule`, `card_mul_card_traceDualSubmodule`,
  `traceDualSubmodule_traceDualSubmodule`, `sum_traceAddChar_traceDualSubmodule`,
  `exists_indicator_subspace`.
- Lemma 2.4 (`lines 217–221`): `norm_sum_mulChar_translate_le_sub_div_sqrt`,
  `norm_sum_mulChar_translate_le`, `exists_ne_zero_isSquare_translate_of_sqrt_lt_card`.
- Lemma 2.5 (`lines 233–236`): `norm_sum_addChar_quadParam_le`.
- Lemma 2.6 (`lines 241–245`): `norm_sum_addChar_eval_le`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2605_21866

namespace QuadraticSubspaceGraph

/-- Scoped `Fintype` structure on any submodule of a finite ambient module, avoiding redundant
`[Fintype V]` or `[DecidablePred (· ∈ V)]` binders in signatures over `Submodule F E`. -/
noncomputable scoped instance instFintypeSubmodule {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Fintype M] (V : Submodule R M) : Fintype V :=
  Fintype.ofFinite V

/-! ### 1. Square Preimages on Affine Cosets -/

section SqPreimage

variable {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E]

/-- For an element `u : E` and an `F`-subspace `V : Submodule F E` of a finite field `E`,
`sqPreimage u V` is the finset `{z : E | z ^ 2 - u ∈ V}` of elements whose square lies in the
affine coset `u + V`. -/
noncomputable def sqPreimage (u : E) (V : Submodule F E) : Finset E := by
  classical
  exact Finset.univ.filter (fun z : E ↦ z ^ 2 - u ∈ V)

/-- Explicit `Finset.filter` unfolding of `sqPreimage`. -/
theorem sqPreimage_def (u : E) (V : Submodule F E) [DecidablePred (fun z : E ↦ z ^ 2 - u ∈ V)] :
    sqPreimage u V = Finset.univ.filter (fun z : E ↦ z ^ 2 - u ∈ V) := by
  unfold sqPreimage
  congr 1

@[simp, grind =]
theorem mem_sqPreimage_iff {u z : E} {V : Submodule F E} :
    z ∈ sqPreimage u V ↔ z ^ 2 - u ∈ V := by
  unfold sqPreimage
  classical
  simp

/-- At `u = 0`, an element `z : E` belongs to `sqPreimage 0 V` if and only if `z ^ 2 ∈ V`. -/
theorem mem_sqPreimage_zero_iff {z : E} {V : Submodule F E} :
    z ∈ sqPreimage 0 V ↔ z ^ 2 ∈ V := by
  rw [mem_sqPreimage_iff, sub_zero]

/-- For `u : E` and `V : Submodule F E`, `sqPreimageCard u V` is the number `(sqPreimage u V).card`
of elements `z : E` such that `z ^ 2 - u ∈ V` (denoted `N(u, V)`). -/
noncomputable def sqPreimageCard (u : E) (V : Submodule F E) : ℕ :=
  (sqPreimage u V).card

/-- Definitional unfolding of `sqPreimageCard`. -/
theorem sqPreimageCard_def (u : E) (V : Submodule F E) :
    sqPreimageCard u V = (sqPreimage u V).card := by unfold sqPreimageCard; rfl

/-- Since `0 ^ 2 = 0 ∈ V`, `sqPreimage 0 V` is nonempty and `1 ≤ sqPreimageCard 0 V`. -/
theorem sqPreimageCard_zero_pos (V : Submodule F E) :
    1 ≤ sqPreimageCard 0 V := by
  rw [sqPreimageCard_def, Finset.one_le_card]
  exact ⟨0, mem_sqPreimage_zero_iff.mpr (by rw [zero_pow two_ne_zero]; exact V.zero_mem)⟩

/-- Every element of `u + V` has at most two square roots in `E`, so
`sqPreimageCard u V ≤ 2 * Fintype.card V`. -/
theorem sqPreimageCard_le_two_mul_card (u : E) (V : Submodule F E) :
    sqPreimageCard u V ≤ 2 * Fintype.card V := by
  classical
  rw [sqPreimageCard_def]
  let f : E → E := fun z ↦ z ^ 2 - u
  have hsub : sqPreimage u V ⊆ (Finset.univ : Finset V).biUnion
      (fun v : V ↦ (sqPreimage u V).filter (fun z ↦ f z = v.1)) := by
    intro z hz
    rw [Finset.mem_biUnion]
    exact ⟨⟨z ^ 2 - u, mem_sqPreimage_iff.mp hz⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
  calc
    (sqPreimage u V).card
      ≤ ∑ v : V, ((sqPreimage u V).filter (fun z ↦ f z = v.1)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _v : V, 2 := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        by_cases hne : ((sqPreimage u V).filter (fun z ↦ f z = v.1)).Nonempty
        · obtain ⟨z₀, hz₀⟩ := hne
          have hz₀_eq : z₀ ^ 2 - u = v.1 := (Finset.mem_filter.mp hz₀).2
          have hpair : (sqPreimage u V).filter (fun z ↦ f z = v.1) ⊆ {z₀, -z₀} := by
            intro z hz
            have hz_eq : z ^ 2 - u = v.1 := (Finset.mem_filter.mp hz).2
            have hsq : z ^ 2 = z₀ ^ 2 := by linear_combination hz_eq - hz₀_eq
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp
          exact (Finset.card_le_card hpair).trans Finset.card_le_two
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          omega
    _ = 2 * Fintype.card V := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- In odd characteristic (`ringChar E ≠ 2`), `sqPreimageCard 0 V = 1` holds if and only if `0` is
the only square in `V`. -/
theorem sqPreimageCard_zero_eq_one_iff (hchar : ringChar E ≠ 2) (V : Submodule F E) :
    sqPreimageCard 0 V = 1 ↔ ∀ v ∈ V, IsSquare v → v = 0 := by
  classical
  have h0_mem : (0 : E) ∈ sqPreimage 0 V :=
    mem_sqPreimage_zero_iff.mpr (by rw [zero_pow two_ne_zero]; exact V.zero_mem)
  constructor
  · intro hcard v hv hsq
    by_contra hv0
    have hcard_sqrts := quadraticChar_card_sqrts hchar v
    rw [(quadraticChar_one_iff_isSquare hv0).mpr hsq] at hcard_sqrts
    have hsub : {z : E | z ^ 2 = v}.toFinset ⊆ sqPreimage 0 V := by
      intro z hz
      rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hz
      exact mem_sqPreimage_zero_iff.mpr (hz.symm ▸ hv)
    have hle : ({z : E | z ^ 2 = v}.toFinset.card : ℤ) ≤ (sqPreimageCard 0 V : ℤ) := by
      rw [sqPreimageCard_def]
      exact_mod_cast Finset.card_le_card hsub
    omega
  · intro h
    rw [sqPreimageCard_def, Finset.card_eq_one]
    refine ⟨0, Finset.ext fun z ↦ ⟨fun hz ↦ Finset.mem_singleton.mpr ?_, fun hz ↦ ?_⟩⟩
    · have hz2 : z ^ 2 = 0 := h (z ^ 2) (mem_sqPreimage_zero_iff.mp hz) ⟨z, sq z⟩
      exact sq_eq_zero_iff.mp hz2
    · rw [Finset.mem_singleton.mp hz]
      exact h0_mem

/-- Exact decomposition of `sqPreimageCard u V` via `quadraticChar E` in odd characteristic:
`(sqPreimageCard u V : ℤ) = Fintype.card V + ∑ v : V, quadraticChar E (u + v.1)`. -/
private lemma sqPreimageCard_eq_card_add_sum_quadraticChar [DecidableEq E]
    (hchar : ringChar E ≠ 2) (u : E) (V : Submodule F E) :
    (sqPreimageCard u V : ℤ) = (Fintype.card V : ℤ) + ∑ v : V, quadraticChar E (u + v.1) := by
  have hpart : sqPreimage u V =
      (Finset.univ : Finset V).biUnion (fun v : V ↦ {z : E | z ^ 2 = u + v.1}.toFinset) := by
    ext z
    simp only [mem_sqPreimage_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Set.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun hz ↦ ⟨⟨z ^ 2 - u, hz⟩, by ring⟩, fun ⟨v, hv⟩ ↦ ?_⟩
    have heq : z ^ 2 - u = v.1 := by linear_combination hv
    rw [heq]
    exact v.2
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset V))
      (fun v : V ↦ {z : E | z ^ 2 = u + v.1}.toFinset) := by
    intro v₁ _ v₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hz₁ hz₂
    apply hne
    ext
    linear_combination hz₁.symm - hz₂.symm
  rw [sqPreimageCard_def, hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  calc
    ∑ v : V, (({z : E | z ^ 2 = u + v.1}.toFinset.card : ℕ) : ℤ)
      = ∑ v : V, (quadraticChar E (u + v.1) + 1) := by
          refine Finset.sum_congr rfl fun v _ ↦ quadraticChar_card_sqrts hchar (u + v.1)
    _ = (Fintype.card V : ℤ) + ∑ v : V, quadraticChar E (u + v.1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            add_comm]

end SqPreimage

/-! ### 2. Square Preimages in Odd-Degree Extensions -/

section OddExtensionSquares

/-- In an odd-degree extension `E / F` of finite fields of odd characteristic (`ringChar E ≠ 2`),
for every `F`-subspace `V : Submodule F E`, the number of elements `z ∈ E` with `z ^ 2 ∈ V` equals
`Fintype.card V`. -/
theorem sqPreimageCard_zero_eq_card_of_odd {F E : Type*} [Field F] [Field E]
    [Fintype E] [Algebra F E] (hchar : ringChar E ≠ 2) (hodd : Odd (Module.finrank F E))
    (V : Submodule F E) :
    sqPreimageCard 0 V = Fintype.card V := by
  classical
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  have hcharF : ringChar F ≠ 2 := by
    rwa [Algebra.ringChar_eq F E]
  obtain ⟨θ, hθ_nsqF⟩ := FiniteField.exists_nonsquare hcharF
  have hθ0 : θ ≠ 0 := by rintro rfl; exact hθ_nsqF IsSquare.zero
  have hθ_powF : θ ^ (Fintype.card F / 2) = -1 := by
    rw [← Nat.card_eq_fintype_card]
    exact TauCeti.FiniteField.pow_card_div_two_eq_neg_one hθ_nsqF
  set q := Fintype.card F
  set n := Module.finrank F E
  have hq_odd : Odd q := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hcharF)
  have hqn_odd : Odd (q ^ n) := hq_odd.pow
  have hcardE : Fintype.card E = q ^ n := Module.card_eq_pow_finrank
  have hq_ge : 1 ≤ q := Fintype.card_pos
  have hgeom_eq : (∑ i ∈ Finset.range n, q ^ i) * (q - 1) = q ^ n - 1 := by
    have h1 := geom_sum_mul (q : ℤ) n
    have hle1 : (1 : ℕ) ≤ q ^ n := Nat.one_le_pow n q hq_ge
    zify [hq_ge, hle1]
    simpa [Int.natCast_pow] using h1
  set m := ∑ i ∈ Finset.range n, q ^ i
  have hm_odd : Odd m := by
    have hmod : m % 2 = (∑ _i ∈ Finset.range n, 1) % 2 := by
      rw [Finset.sum_nat_mod]
      refine congrArg (· % 2) (Finset.sum_congr rfl fun i _ ↦ ?_)
      exact Nat.odd_iff.mp hq_odd.pow
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hmod
    exact Nat.odd_iff.mpr (hmod.trans (Nat.odd_iff.mp hodd))
  have hdiv_eq : (Fintype.card E / 2) = (q / 2) * m := by
    have h2q : 2 * (q / 2) = q - 1 := by
      have := Nat.div_add_mod q 2
      have hmod := Nat.odd_iff.mp hq_odd
      omega
    have h2E : 2 * (Fintype.card E / 2) = q ^ n - 1 := by
      have := Nat.div_add_mod (Fintype.card E) 2
      have hmod : Fintype.card E % 2 = 1 := hcardE ▸ Nat.odd_iff.mp hqn_odd
      omega
    have hmul2 : 2 * (Fintype.card E / 2) = 2 * ((q / 2) * m) := by
      calc
        2 * (Fintype.card E / 2) = q ^ n - 1 := h2E
        _ = m * (q - 1) := hgeom_eq.symm
        _ = m * (2 * (q / 2)) := by rw [h2q]
        _ = 2 * ((q / 2) * m) := by ring
    omega
  set θE : E := algebraMap F E θ
  have hθE0 : θE ≠ 0 := (map_ne_zero (algebraMap F E)).mpr hθ0
  have hθE_pow : θE ^ (Fintype.card E / 2) = -1 := by
    rw [hdiv_eq, pow_mul, ← map_pow, hθ_powF, map_neg, map_one, hm_odd.neg_one_pow]
  have hθE_nsq : ¬ IsSquare θE := by
    rw [FiniteField.isSquare_iff hchar hθE0, hθE_pow]
    exact Ring.neg_one_ne_one_of_char_ne_two hchar
  let η : MulChar E ℤ := quadraticChar E
  have hη_θ : η θE = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hθE_nsq
  have hsum_zero : ∑ v : V, η v.1 = 0 := by
    let e : V ≃ V :=
      { toFun := fun v ↦ ⟨θ • v.1, V.smul_mem θ v.2⟩
        invFun := fun v ↦ ⟨θ⁻¹ • v.1, V.smul_mem θ⁻¹ v.2⟩
        left_inv := fun v ↦ Subtype.ext (by simp [inv_smul_smul₀ hθ0])
        right_inv := fun v ↦ Subtype.ext (by simp [smul_inv_smul₀ hθ0]) }
    have hshift : ∑ v : V, η v.1 = -(∑ v : V, η v.1) := by
      calc
        ∑ v : V, η v.1 = ∑ v : V, η (e v).1 := (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
        _ = ∑ v : V, η (θE * v.1) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              change η (θ • v.1) = η (θE * v.1)
              rw [Algebra.smul_def]
        _ = ∑ v : V, (-1 * η v.1) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [map_mul, hη_θ]
        _ = -(∑ v : V, η v.1) := by simp [Finset.sum_neg_distrib]
    omega
  have hcard_int := sqPreimageCard_eq_card_add_sum_quadraticChar hchar 0 V
  simp only [zero_add] at hcard_int
  rw [hsum_zero, add_zero] at hcard_int
  exact Int.ofNat.inj hcard_int

end OddExtensionSquares

/-! ### 3. Trace-Dual Subspace, Annihilating Characters, and Subspace Indicator Sums -/

section TraceDualDef

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- For an `F`-subspace `V : Submodule F E` of a field extension `E / F`, `traceDualSubmodule V` is
the trace-orthogonal `F`-subspace `{u : E | ∀ v ∈ V, Algebra.trace F E (u * v) = 0}`. -/
noncomputable def traceDualSubmodule (V : Submodule F E) : Submodule F E where
  carrier := {u : E | ∀ v ∈ V, Algebra.trace F E (u * v) = 0}
  zero_mem' v _ := by rw [zero_mul, map_zero]
  add_mem' {u₁ u₂} hu₁ hu₂ v hv := by rw [add_mul, map_add, hu₁ v hv, hu₂ v hv, add_zero]
  smul_mem' c u hu v hv := by
    rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def, LinearMap.map_smul, hu v hv, smul_zero]

/-- Explicit carrier characterization of `traceDualSubmodule`. -/
theorem traceDualSubmodule_def (V : Submodule F E) :
    (traceDualSubmodule V : Set E) = {u : E | ∀ v ∈ V, Algebra.trace F E (u * v) = 0} := by
  unfold traceDualSubmodule; rfl

@[simp, grind =]
theorem mem_traceDualSubmodule_iff {V : Submodule F E} {u : E} :
    u ∈ traceDualSubmodule V ↔ ∀ v ∈ V, Algebra.trace F E (u * v) = 0 := by
  unfold traceDualSubmodule; rfl

private lemma traceDualSubmodule_eq_orthogonal (V : Submodule F E) :
    traceDualSubmodule V = (Algebra.traceForm F E).orthogonal V := by
  ext u
  simp only [mem_traceDualSubmodule_iff, LinearMap.BilinForm.mem_orthogonal_iff,
    Algebra.traceForm_apply, mul_comm u]

end TraceDualDef

section TraceDualAndIndicator

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The `F`-dimension of `traceDualSubmodule V` equals
`Module.finrank F E - Module.finrank F V`. -/
theorem finrank_traceDualSubmodule [Finite E] (V : Submodule F E) :
    Module.finrank F (traceDualSubmodule V) = Module.finrank F E - Module.finrank F V := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype E := Fintype.ofFinite E
  rw [traceDualSubmodule_eq_orthogonal]
  exact LinearMap.BilinForm.finrank_orthogonal (traceForm_nondegenerate F E) V

/-- The cardinality of `traceDualSubmodule V` equals
`(Fintype.card F) ^ (Module.finrank F E - Module.finrank F V)`. -/
theorem card_traceDualSubmodule [Fintype F] [Fintype E] (V : Submodule F E) :
    Fintype.card (traceDualSubmodule V) =
      (Fintype.card F) ^ (Module.finrank F E - Module.finrank F V) := by
  rw [Module.card_eq_pow_finrank (K := F) (V := traceDualSubmodule V),
    finrank_traceDualSubmodule]

/-- The product of the cardinalities of `V` and `traceDualSubmodule V` equals `Fintype.card E`. -/
theorem card_mul_card_traceDualSubmodule [Fintype E] (V : Submodule F E) :
    Fintype.card V * Fintype.card (traceDualSubmodule V) = Fintype.card E := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  have hle : Module.finrank F V ≤ Module.finrank F E := Submodule.finrank_le V
  rw [Module.card_eq_pow_finrank (K := F) (V := V), card_traceDualSubmodule, ← pow_add,
    Nat.add_sub_of_le hle, Module.card_eq_pow_finrank (K := F) (V := E)]

@[simp]
theorem traceDualSubmodule_traceDualSubmodule [Finite E] (V : Submodule F E) :
    traceDualSubmodule (traceDualSubmodule V) = V := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype E := Fintype.ofFinite E
  rw [traceDualSubmodule_eq_orthogonal, traceDualSubmodule_eq_orthogonal]
  exact LinearMap.BilinForm.orthogonal_orthogonal (traceForm_nondegenerate F E)
    (Algebra.traceForm_isSymm F).isRefl V

private lemma sum_addSubgroup_addChar_eq_ite {G : Type*} [AddGroup G] (H : AddSubgroup G)
    [Fintype H] (ψ : AddChar G ℂ) [Decidable (∀ u : H, ψ u.1 = 1)] :
    ∑ u : H, ψ u.1 = if ∀ u : H, ψ u.1 = 1 then (Fintype.card H : ℂ) else 0 := by
  let ψH : AddChar H ℂ := ψ.compAddMonoidHom H.subtype
  have hsum : (∑ u : H, ψ u.1) = ∑ u : H, ψH u := rfl
  rw [hsum]
  split_ifs with htriv
  · exact AddChar.sum_eq_card_of_eq_one (DFunLike.ext _ _ htriv)
  · exact AddChar.sum_eq_zero_of_ne_one fun h1 ↦ htriv (DFunLike.congr_fun h1)

/-- **Additive-character indicator sum over `traceDualSubmodule V`**: for a finite field extension
`E / F` of prime characteristic `p`, an `F`-subspace `V : Submodule F E`, and `x : E`, summing
`(FiniteField.traceAddChar p E).mulShift u.1 x` over `u : traceDualSubmodule V` evaluates to
`Fintype.card (traceDualSubmodule V)` if `x ∈ V`, and `0` otherwise. -/
theorem sum_traceAddChar_traceDualSubmodule [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p]
    (V : Submodule F E) (x : E) :
    ∑ u : traceDualSubmodule V, (FiniteField.traceAddChar p E).mulShift u.1 x =
      by classical exact if x ∈ V then (Fintype.card (traceDualSubmodule V) : ℂ) else 0 := by
  classical
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  have _ : CharP F p := (algebraMap F E).charP (algebraMap F E).injective p
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : Algebra (ZMod p) E := ZMod.algebra E p
  have _ : IsScalarTower (ZMod p) F E := IsScalarTower.of_algebraMap_eq fun r ↦ by
    have h := RingHom.congr_fun
      (Subsingleton.elim ((algebraMap F E).comp (algebraMap (ZMod p) F)) (algebraMap (ZMod p) E)) r
    exact h.symm
  let H : AddSubgroup E := (traceDualSubmodule V).toAddSubgroup
  let _ : Fintype H := instFintypeSubmodule (traceDualSubmodule V)
  let ψx : AddChar E ℂ := (FiniteField.traceAddChar p E).mulShift x
  have hcongr : (∑ u : traceDualSubmodule V, (FiniteField.traceAddChar p E).mulShift u.1 x) =
      ∑ u : H, ψx u.1 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [ψx, AddChar.mulShift_apply, mul_comm u.1 x]
  rw [hcongr, sum_addSubgroup_addChar_eq_ite H ψx]
  have hiff : (∀ u : H, ψx u.1 = 1) ↔ x ∈ V := by
    constructor
    · intro htriv
      rw [← traceDualSubmodule_traceDualSubmodule V, mem_traceDualSubmodule_iff]
      intro u hu
      by_contra htr_ne
      obtain ⟨c, hc⟩ := FiniteField.exists_trace_mul_ne_zero p htr_ne
      have hcu_mem : c • u ∈ traceDualSubmodule V := (traceDualSubmodule V).smul_mem c hu
      have hφ1 : ψx (c • u) = 1 := htriv ⟨c • u, hcu_mem⟩
      have htr0 : Algebra.trace (ZMod p) E (x * (c • u)) = 0 := by
        have h1 : FiniteField.traceAddChar p E (x * (c • u)) = 1 := by
          simpa only [ψx, AddChar.mulShift_apply] using hφ1
        exact (FiniteField.traceAddChar_eq_one_iff p (x * (c • u))).mp h1
      have htower : Algebra.trace (ZMod p) E (x * (c • u)) =
          Algebra.trace (ZMod p) F (Algebra.trace F E (x * u) * c) := by
        have hmul : x * (c • u) = c • (x * u) := by
          rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]
        rw [hmul, ← Algebra.trace_trace (R := ZMod p) (S := F) (T := E), LinearMap.map_smul,
          smul_eq_mul, mul_comm]
      exact hc (htower ▸ htr0)
    · intro hx u
      have hux0 : Algebra.trace F E (u.1 * x) = 0 := mem_traceDualSubmodule_iff.mp u.2 x hx
      have htr0 : Algebra.trace (ZMod p) E (x * u.1) = 0 := by
        rw [mul_comm, ← Algebra.trace_trace (R := ZMod p) (S := F) (T := E), hux0, map_zero]
      change FiniteField.traceAddChar p E (x * u.1) = 1
      exact (FiniteField.traceAddChar_eq_one_iff p (x * u.1)).mpr htr0
  by_cases hx : x ∈ V
  · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx]
    rfl
  · rw [ite_eq_right (mt hiff.mp hx), ite_eq_right hx]

/-- **Subspace indicator formula via additive characters**: if `V : Submodule F E` has cardinality
`(Fintype.card F) ^ j`, then there exists an `F`-subspace `W : Submodule F E` of cardinality
`(Fintype.card F) ^ (Module.finrank F E - j)` whose trace-shifted additive characters sum to
`(Fintype.card F) ^ (Module.finrank F E - j)` on `V` and `0` outside `V`. -/
theorem exists_indicator_subspace [Fintype F] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p]
    {V : Submodule F E} {j : ℕ} (hj : Fintype.card V = (Fintype.card F) ^ j) :
    ∃ W : Submodule F E,
      Fintype.card W = (Fintype.card F) ^ (Module.finrank F E - j) ∧
      ∀ x : E, (∑ u : W, (FiniteField.traceAddChar p E).mulShift u.1 x) =
        by classical exact
          if x ∈ V then ((Fintype.card F : ℂ) ^ (Module.finrank F E - j)) else 0 := by
  classical
  have hj_eq : j = Module.finrank F V := by
    have hcard := Module.card_eq_pow_finrank (K := F) (V := V)
    exact Nat.pow_right_injective Fintype.one_lt_card (hj.symm.trans hcard)
  subst hj_eq
  refine ⟨traceDualSubmodule V, card_traceDualSubmodule V, fun x ↦ ?_⟩
  rw [sum_traceAddChar_traceDualSubmodule p V x, card_traceDualSubmodule]
  split_ifs <;> push_cast <;> rfl

end TraceDualAndIndicator

section AnnihilatingCharacters

/-- For any proper additive subgroup `V ≠ ⊤` of a finite field `E`, there exists a nontrivial
complex additive character `ψ : AddChar E ℂ` (`ψ ≠ 1`) such that `ψ v = 1` for every `v ∈ V`. -/
theorem exists_nontrivial_addChar_addSubgroup_eq_one_of_ne_top {E : Type*} [Field E] [Finite E]
    {V : AddSubgroup E} (hV : V ≠ ⊤) :
    ∃ ψ : AddChar E ℂ, ψ ≠ 1 ∧ ∀ v ∈ V, ψ v = 1 := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  have hx : ∃ x : E, x ∉ V := by
    by_contra! hall
    exact hV (top_unique fun x _ ↦ hall x)
  obtain ⟨x, hx⟩ := hx
  let q : E →+ E ⧸ V := QuotientAddGroup.mk' V
  have hqx : q x ≠ 0 := by
    intro h0
    exact hx ((QuotientAddGroup.eq_zero_iff x).mp h0)
  obtain ⟨φ, hφ⟩ := AddChar.exists_apply_ne_zero.mpr hqx
  refine ⟨φ.compAddMonoidHom q, ?_, fun v hv ↦ ?_⟩
  · rw [AddChar.ne_one_iff]
    exact ⟨x, hφ⟩
  · change φ (QuotientAddGroup.mk v) = 1
    rw [(QuotientAddGroup.eq_zero_iff v).mpr hv, AddChar.map_zero_eq_one]

/-- For any proper `F`-subspace `V ≠ ⊤` of a finite field extension `E / F`, there exists a
nontrivial complex additive character `ψ : AddChar E ℂ` (`ψ ≠ 1`) such that `ψ v = 1` for every
`v ∈ V`. -/
theorem exists_nontrivial_addChar_submodule_eq_one_of_ne_top {F E : Type*} [Field F] [Field E]
    [Finite E] [Algebra F E] {V : Submodule F E} (hV : V ≠ ⊤) :
    ∃ ψ : AddChar E ℂ, ψ ≠ 1 ∧ ∀ v ∈ V, ψ v = 1 := by
  have hV_add : V.toAddSubgroup ≠ ⊤ := by
    intro htop
    apply hV
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ by
      have : x ∈ V.toAddSubgroup := htop ▸ trivial
      exact this⟩
  exact exists_nontrivial_addChar_addSubgroup_eq_one_of_ne_top hV_add

end AnnihilatingCharacters

/-! ### 4. Multiplicative Character Sums over Affine Subspaces and Square Preimage Deviation -/

section AffineMulCharBound

variable {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E]

private lemma norm_mulChar_le_one {R : Type*} [CommRing R] [Finite R] (χ : MulChar R ℂ)
    (x : R) : ‖χ x‖ ≤ 1 := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  by_cases hu : IsUnit x
  · obtain ⟨u, rfl⟩ := hu
    have hroot : MulChar.equivToUnitHom χ u ∈ rootsOfUnity (Fintype.card Rˣ) ℂ :=
      MulChar.apply_mem_rootsOfUnity u
    exact (Complex.norm_eq_one_of_mem_rootsOfUnity hroot).le
  · rw [χ.map_nonunit hu, norm_zero]
    exact zero_le_one

private lemma mulChar_mul_gaussSum_inv {K : Type*} [Field K] [Fintype K]
    {χ : MulChar K ℂ} (hχ : χ ≠ 1) (ψ : AddChar K ℂ) (z : K) :
    χ z * gaussSum χ⁻¹ ψ = ∑ a : K, χ⁻¹ a * ψ (a * z) := by
  by_cases hz : z = 0
  · subst hz
    have hχinv : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
    simp only [MulChar.map_zero, zero_mul, mul_zero, AddChar.map_zero_eq_one, mul_one]
    exact (MulChar.sum_eq_zero_of_ne_one hχinv).symm
  · let uz : Kˣ := Units.mk0 z hz
    calc
      χ z * gaussSum χ⁻¹ ψ = χ uz * gaussSum χ⁻¹ ψ := rfl
      _ = gaussSum χ⁻¹ (ψ.mulShift uz) := by
            have h1 := gaussSum_mulShift χ⁻¹ ψ uz
            rw [MulChar.inv_apply_eq_inv', inv_mul_eq_iff_eq_mul₀] at h1
            · exact h1.symm
            · exact (uz.isUnit.map χ).ne_zero
      _ = ∑ a : K, χ⁻¹ a * ψ (a * z) := by
            simp only [gaussSum, AddChar.mulShift_apply, uz, Units.val_mk0, mul_comm z]

/-- **Refined multiplicative character sum bound over an affine subspace**: for a nontrivial
multiplicative character `χ : MulChar E ℂ` (`χ ≠ 1`), an `F`-subspace `V : Submodule F E`, and
`y : E`,
`‖∑ v : V, χ (y + v.1)‖ ≤ (Fintype.card E - Fintype.card V) / √(Fintype.card E)`. -/
theorem norm_sum_mulChar_translate_le_sub_div_sqrt (V : Submodule F E)
    {χ : MulChar E ℂ} (hχ : χ ≠ 1) (y : E) :
    ‖∑ v : V, χ (y + v.1)‖ ≤
      ((Fintype.card E - Fintype.card V : ℕ) : ℝ) / Real.sqrt (Fintype.card E) := by
  classical
  set p := ringChar E
  have _ : Fact p.Prime := ⟨CharP.char_is_prime E p⟩
  let _ : CharP E p := ringChar.charP E
  set ψ₀ : AddChar E ℂ := FiniteField.traceAddChar p E
  have hψ₀ : ψ₀.IsPrimitive := FiniteField.isPrimitive_traceAddChar p E
  have hχinv : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hnormG : ‖gaussSum χ⁻¹ ψ₀‖ = Real.sqrt (Fintype.card E) :=
    TauCeti.norm_gaussSum hχinv hψ₀
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card E) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  let W := traceDualSubmodule V
  have hfourier : (∑ v : V, χ (y + v.1)) * gaussSum χ⁻¹ ψ₀ =
      (Fintype.card V : ℂ) * ∑ a : W, χ⁻¹ a.1 * ψ₀ (a.1 * y) := by
    calc
      (∑ v : V, χ (y + v.1)) * gaussSum χ⁻¹ ψ₀
        = ∑ v : V, χ (y + v.1) * gaussSum χ⁻¹ ψ₀ := Finset.sum_mul _ _ _
      _ = ∑ v : V, ∑ a : E, χ⁻¹ a * ψ₀ (a * (y + v.1)) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            exact mulChar_mul_gaussSum_inv hχ ψ₀ (y + v.1)
      _ = ∑ a : E, χ⁻¹ a * ψ₀ (a * y) * (∑ v : V, ψ₀.mulShift a v.1) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [mul_add, AddChar.map_add_eq_mul, AddChar.mulShift_apply]
            ring
      _ = ∑ a : E, (if a ∈ W then χ⁻¹ a * ψ₀ (a * y) * (Fintype.card V : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            let eVW : V ≃ traceDualSubmodule W :=
              { toFun := fun v ↦ ⟨v.1, (traceDualSubmodule_traceDualSubmodule V).symm ▸ v.2⟩
                invFun := fun v ↦ ⟨v.1, (traceDualSubmodule_traceDualSubmodule V) ▸ v.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            have hcongr : (∑ v : V, ψ₀.mulShift a v.1) =
                ∑ v : traceDualSubmodule W, ψ₀.mulShift v.1 a :=
              Fintype.sum_equiv eVW _ _ fun v ↦ by
                simp only [eVW, Equiv.coe_fn_mk, AddChar.mulShift_apply, mul_comm a v.1]
            rw [hcongr, sum_traceAddChar_traceDualSubmodule p W a,
              traceDualSubmodule_traceDualSubmodule]
            split_ifs <;> ring
      _ = ∑ a : W, χ⁻¹ a.1 * ψ₀ (a.1 * y) * (Fintype.card V : ℂ) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).2⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun b _ ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
              (fun _ _ ↦ rfl)
      _ = (Fintype.card V : ℂ) * ∑ a : W, χ⁻¹ a.1 * ψ₀ (a.1 * y) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hsumW_le : ‖∑ a : W, χ⁻¹ a.1 * ψ₀ (a.1 * y)‖ ≤ ((Fintype.card W - 1 : ℕ) : ℝ) := by
    have herase : (∑ a : W, χ⁻¹ a.1 * ψ₀ (a.1 * y)) =
        ∑ a ∈ (Finset.univ : Finset W).erase 0, χ⁻¹ a.1 * ψ₀ (a.1 * y) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : W))]
      simp only [Submodule.coe_zero, MulChar.map_zero, zero_mul, zero_add]
    rw [herase]
    calc
      ‖∑ a ∈ (Finset.univ : Finset W).erase 0, χ⁻¹ a.1 * ψ₀ (a.1 * y)‖
        ≤ ∑ a ∈ (Finset.univ : Finset W).erase 0, ‖χ⁻¹ a.1 * ψ₀ (a.1 * y)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _a ∈ (Finset.univ : Finset W).erase 0, (1 : ℝ) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [norm_mul, ψ₀.norm_apply, mul_one]
          exact norm_mulChar_le_one χ⁻¹ a.1
      _ = ((Fintype.card W - 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : W)),
            Finset.card_univ, nsmul_eq_mul, mul_one]
  have hprod_le : ‖∑ v : V, χ (y + v.1)‖ * Real.sqrt (Fintype.card E) ≤
      ((Fintype.card E - Fintype.card V : ℕ) : ℝ) := by
    have hnorm_eq := congrArg norm hfourier
    rw [norm_mul, hnormG, norm_mul, Complex.norm_natCast] at hnorm_eq
    calc
      ‖∑ v : V, χ (y + v.1)‖ * Real.sqrt (Fintype.card E)
        = (Fintype.card V : ℝ) * ‖∑ a : W, χ⁻¹ a.1 * ψ₀ (a.1 * y)‖ := hnorm_eq
      _ ≤ (Fintype.card V : ℝ) * ((Fintype.card W - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsumW_le (Nat.cast_nonneg _)
      _ = ((Fintype.card E - Fintype.card V : ℕ) : ℝ) := by
          have hmul : Fintype.card V * (Fintype.card W - 1) = Fintype.card E - Fintype.card V := by
            rw [Nat.mul_sub_left_distrib, mul_one, card_mul_card_traceDualSubmodule]
          exact_mod_cast hmul
  exact (le_div_iff₀ hsqrt_pos).mpr hprod_le

/-- **Multiplicative character sum bound over an affine subspace**: for a nontrivial multiplicative
character `χ : MulChar E ℂ` (`χ ≠ 1`), an `F`-subspace `V : Submodule F E`, and `y : E`,
`‖∑ v : V, χ (y + v.1)‖ ≤ √(Fintype.card E)`. -/
theorem norm_sum_mulChar_translate_le (V : Submodule F E)
    {χ : MulChar E ℂ} (hχ : χ ≠ 1) (y : E) :
    ‖∑ v : V, χ (y + v.1)‖ ≤ Real.sqrt (Fintype.card E) := by
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card E) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine (norm_sum_mulChar_translate_le_sub_div_sqrt V hχ y).trans ?_
  rw [div_le_iff₀ hsqrt_pos, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact_mod_cast Nat.sub_le (Fintype.card E) (Fintype.card V)

/-- In odd characteristic (`ringChar E ≠ 2`), if `√(Fintype.card E) < Fintype.card V`, then every
affine translate `y + V` contains a nonzero square of `E`. -/
theorem exists_ne_zero_isSquare_translate_of_sqrt_lt_card (hchar : ringChar E ≠ 2)
    {V : Submodule F E} (hcard : Real.sqrt (Fintype.card E) < (Fintype.card V : ℝ)) (y : E) :
    ∃ v ∈ V, y + v ≠ 0 ∧ IsSquare (y + v) := by
  classical
  by_contra! hall
  let η : MulChar E ℤ := quadraticChar E
  let χ : MulChar E ℂ := η.ringHomComp (Int.castRingHom ℂ)
  have hχ_ne_one : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hchar)
  have hbound := norm_sum_mulChar_translate_le_sub_div_sqrt V hχ_ne_one y
  have hV_le_E : Fintype.card V ≤ Fintype.card E :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hsum_le : (∑ v : V, η (y + v.1)) ≤ 1 - (Fintype.card V : ℤ) := by
    by_cases hneg : (-y) ∈ V
    · let v₀ : V := ⟨-y, hneg⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
      have hv₀ : η (y + v₀.1) = 0 := by simp [v₀, η]
      have hrest : ∑ v ∈ (Finset.univ : Finset V).erase v₀, η (y + v.1) =
          -((Fintype.card V : ℤ) - 1) := by
        have hall_neg : ∀ v ∈ (Finset.univ : Finset V).erase v₀, η (y + v.1) = -1 := by
          intro v hv
          have hv_ne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
          have hy_ne : y + v.1 ≠ 0 := by
            intro h0
            apply hv_ne
            ext
            linear_combination h0
          exact quadraticChar_neg_one_iff_not_isSquare.mpr (hall v.1 v.2 hy_ne)
        rw [Finset.sum_congr rfl hall_neg, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, nsmul_eq_mul]
        omega
      omega
    · have hall_neg : ∀ v : V, η (y + v.1) = -1 := by
        intro v
        have hy_ne : y + v.1 ≠ 0 := by
          intro h0
          apply hneg
          have hveq : -y = v.1 := by linear_combination -h0
          rw [hveq]
          exact v.2
        exact quadraticChar_neg_one_iff_not_isSquare.mpr (hall v.1 v.2 hy_ne)
      simp only [hall_neg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      omega
  have hnorm_ge : ((Fintype.card V : ℝ) - 1) ≤ ‖∑ v : V, χ (y + v.1)‖ := by
    have hcast : (∑ v : V, χ (y + v.1)) = ((∑ v : V, η (y + v.1) : ℤ) : ℂ) := by
      simp [χ]
    rw [hcast, Complex.norm_intCast]
    have habs : ((Fintype.card V : ℤ) - 1) ≤ |∑ v : V, η (y + v.1)| :=
      (le_neg.mpr (by omega)).trans (neg_le_abs _)
    exact_mod_cast habs
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card E) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hineq : ((Fintype.card V : ℝ) - 1) * Real.sqrt (Fintype.card E) ≤
      (Fintype.card E : ℝ) - (Fintype.card V : ℝ) := by
    have h1 := (le_div_iff₀ hsqrt_pos).mp (hnorm_ge.trans hbound)
    rwa [Nat.cast_sub hV_le_E] at h1
  have hsq : Real.sqrt (Fintype.card E) * Real.sqrt (Fintype.card E) = (Fintype.card E : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  nlinarith

/-- **Uniform coset square-preimage bound**: in odd characteristic (`ringChar E ≠ 2`), for every
`u : E` and every `F`-subspace `V : Submodule F E`,
`|(sqPreimageCard u V : ℝ) - (Fintype.card V : ℝ)| ≤ √(Fintype.card E)`. -/
theorem abs_sqPreimageCard_sub_card_le_sqrt (hchar : ringChar E ≠ 2)
    (u : E) (V : Submodule F E) :
    |(sqPreimageCard u V : ℝ) - (Fintype.card V : ℝ)| ≤ Real.sqrt (Fintype.card E) := by
  classical
  let η : MulChar E ℤ := quadraticChar E
  let χ : MulChar E ℂ := η.ringHomComp (Int.castRingHom ℂ)
  have hχ_ne_one : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hchar)
  have hdecomp : ((sqPreimageCard u V : ℝ) - (Fintype.card V : ℝ)) =
      ((∑ v : V, η (u + v.1) : ℤ) : ℝ) := by
    have hint : ((sqPreimageCard u V : ℤ) : ℝ) =
        ((Fintype.card V : ℤ) : ℝ) + ((∑ v : V, η (u + v.1) : ℤ) : ℝ) := by
      exact_mod_cast sqPreimageCard_eq_card_add_sum_quadraticChar hchar u V
    rw [Int.cast_natCast, Int.cast_natCast] at hint
    linarith
  have hcast : (∑ v : V, χ (u + v.1)) = ((∑ v : V, η (u + v.1) : ℤ) : ℂ) := by
    simp [χ]
  have hnorm : |((∑ v : V, η (u + v.1) : ℤ) : ℝ)| = ‖∑ v : V, χ (u + v.1)‖ := by
    rw [hcast, Complex.norm_intCast]
  rw [hdecomp, hnorm]
  exact norm_sum_mulChar_translate_le V hχ_ne_one u

end AffineMulCharBound

/-! ### 5. Bilinear Quadratic Exponential Sum Bound -/

section BilinearQuadBound

/-- **Bilinear character sum bound for `X ^ 2 + b * X * Y + Y ^ 2`**: over any finite field `E`,
for any `b : E` with `b ≠ 0`, any nontrivial additive character `ψ : AddChar E ℂ` (`ψ ≠ 1`), and
any finsets `A B : Finset E`,
`‖∑ x ∈ A, ∑ y ∈ B, ψ (x ^ 2 + b * x * y + y ^ 2)‖ ≤ √(|E| * |A| * |B|)`. -/
theorem norm_sum_addChar_quadParam_le {E : Type*} [Field E] [Fintype E]
    {b : E} (hb : b ≠ 0) {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) (A B : Finset E) :
    ‖∑ x ∈ A, ∑ y ∈ B, ψ (x ^ 2 + b * x * y + y ^ 2)‖ ≤
      Real.sqrt ((Fintype.card E : ℝ) * (A.card : ℝ) * (B.card : ℝ)) := by
  classical
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  let S : E → ℂ := fun x ↦ ∑ y ∈ B, ψ (b * x * y + y ^ 2)
  have hsplit : (∑ x ∈ A, ∑ y ∈ B, ψ (x ^ 2 + b * x * y + y ^ 2)) =
      ∑ x ∈ A, ψ (x ^ 2) * S x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← ψ.map_add_eq_mul, add_assoc]
  have htri : ‖∑ x ∈ A, ψ (x ^ 2) * S x‖ ≤ ∑ x ∈ A, ‖S x‖ := by
    calc
      ‖∑ x ∈ A, ψ (x ^ 2) * S x‖ ≤ ∑ x ∈ A, ‖ψ (x ^ 2) * S x‖ := norm_sum_le _ _
      _ = ∑ x ∈ A, ‖S x‖ := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [norm_mul, ψ.norm_apply, one_mul]
  have hcs : (∑ x ∈ A, ‖S x‖) ^ 2 ≤ (A.card : ℝ) * ∑ x ∈ A, ‖S x‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ ↦ (1 : ℝ)) (fun x ↦ ‖S x‖)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
  have hsub : ∑ x ∈ A, ‖S x‖ ^ 2 ≤ ∑ x : E, ‖S x‖ ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun x ↦ sq_nonneg ‖S x‖
  have horth : ((∑ x : E, ‖S x‖ ^ 2 : ℝ) : ℂ) = (Fintype.card E : ℂ) * (B.card : ℂ) := by
    push_cast
    calc
      ∑ x : E, ((‖S x‖ : ℂ) ^ 2)
        = ∑ x : E, S x * starRingEnd ℂ (S x) := by
            refine Finset.sum_congr rfl fun x _ ↦ (Complex.mul_conj' (S x)).symm
      _ = ∑ x : E, ∑ y₁ ∈ B, ∑ y₂ ∈ B,
            ψ (b * x * y₁ + y₁ ^ 2) * ψ (-(b * x * y₂ + y₂ ^ 2)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            dsimp only [S]
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
            rw [ψ.map_neg_eq_conj]
      _ = ∑ y₁ ∈ B, ∑ y₂ ∈ B, ψ (y₁ ^ 2 - y₂ ^ 2) *
            ∑ x : E, ψ.mulShift (b * (y₁ - y₂)) x := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [AddChar.mulShift_apply, ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
            congr 1
            ring
      _ = ∑ y₁ ∈ B, ∑ y₂ ∈ B,
            (if y₁ = y₂ then (Fintype.card E : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
            have hshift : (∑ x : E, ψ.mulShift (b * (y₁ - y₂)) x) =
                if b * (y₁ - y₂) = 0 then (Fintype.card E : ℂ) else 0 := by
              simp_rw [AddChar.mulShift_apply, mul_comm (b * (y₁ - y₂))]
              simpa using AddChar.sum_mulShift (b * (y₁ - y₂)) hprim
            rw [hshift, mul_eq_zero, or_iff_right hb, sub_eq_zero]
            split_ifs with h
            · subst h
              rw [sub_self, ψ.map_zero_eq_one, one_mul]
            · rw [mul_zero]
      _ = (Fintype.card E : ℂ) * (B.card : ℂ) := by
            have hinner : ∀ y₁ ∈ B,
                (∑ y₂ ∈ B, if y₁ = y₂ then (Fintype.card E : ℂ) else 0) =
                  (Fintype.card E : ℂ) := fun y₁ hy₁ ↦ by
              rw [Finset.sum_ite_eq B y₁ (fun _ ↦ (Fintype.card E : ℂ)), ite_eq_left hy₁]
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have horth_real : ∑ x : E, ‖S x‖ ^ 2 = (Fintype.card E : ℝ) * (B.card : ℝ) := by
    exact_mod_cast horth
  have hsq_le : ‖∑ x ∈ A, ∑ y ∈ B, ψ (x ^ 2 + b * x * y + y ^ 2)‖ ^ 2 ≤
      (Fintype.card E : ℝ) * (A.card : ℝ) * (B.card : ℝ) := by
    rw [hsplit]
    have h1 : ‖∑ x ∈ A, ψ (x ^ 2) * S x‖ ^ 2 ≤ (∑ x ∈ A, ‖S x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    calc
      ‖∑ x ∈ A, ψ (x ^ 2) * S x‖ ^ 2 ≤ (A.card : ℝ) * ∑ x ∈ A, ‖S x‖ ^ 2 := h1.trans hcs
      _ ≤ (A.card : ℝ) * ∑ x : E, ‖S x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
      _ = (Fintype.card E : ℝ) * (A.card : ℝ) * (B.card : ℝ) := by
          rw [horth_real]
          ring
  exact Real.le_sqrt_of_sq_le hsq_le

end BilinearQuadBound

/-! ### 6. Univariate Weil Bound for Additive Character Sums -/

section WeilPolynomialBound

private lemma residue_algebraMap_adicOfIrreducible_X_sub_C {F : Type*} [Field F]
    (f : Polynomial F) (a : F) :
    let P := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
    have hmem : algebraMap (Polynomial F) (RatFunc F) f ∈ P.integers := by
      by_contra hnot
      exact TauCeti.Place.adicOfIrreducible_ne_infty (Polynomial.irreducible_X_sub_C a)
        (TauCeti.Place.exists_algebraMap_notMem_integers_iff_eq_infty.mp ⟨f, hnot⟩)
    IsLocalRing.residue P.integers ⟨algebraMap (Polynomial F) (RatFunc F) f, hmem⟩ =
      algebraMap F P.ResidueField (f.eval a) := by
  intro P hmem
  induction f using Polynomial.induction_on' with
  | add g₁ g₂ ih₁ ih₂ =>
    have hg₁ : algebraMap (Polynomial F) (RatFunc F) g₁ ∈ P.integers := by
      by_contra hnot
      exact TauCeti.Place.adicOfIrreducible_ne_infty (Polynomial.irreducible_X_sub_C a)
        (TauCeti.Place.exists_algebraMap_notMem_integers_iff_eq_infty.mp ⟨g₁, hnot⟩)
    have hg₂ : algebraMap (Polynomial F) (RatFunc F) g₂ ∈ P.integers := by
      by_contra hnot
      exact TauCeti.Place.adicOfIrreducible_ne_infty (Polynomial.irreducible_X_sub_C a)
        (TauCeti.Place.exists_algebraMap_notMem_integers_iff_eq_infty.mp ⟨g₂, hnot⟩)
    have hsub : (⟨algebraMap (Polynomial F) (RatFunc F) (g₁ + g₂), hmem⟩ : P.integers) =
        ⟨algebraMap (Polynomial F) (RatFunc F) g₁, hg₁⟩ +
          ⟨algebraMap (Polynomial F) (RatFunc F) g₂, hg₂⟩ :=
      Subtype.ext (map_add _ g₁ g₂)
    rw [hsub, map_add, ih₁, ih₂, Polynomial.eval_add, map_add]
  | monomial n c =>
    have hX : (RatFunc.X : RatFunc F) ∈ P.integers :=
      TauCeti.Place.X_mem_integers_adicOfIrreducible _
    have hsub : (⟨algebraMap (Polynomial F) (RatFunc F) (Polynomial.monomial n c), hmem⟩ :
        P.integers) =
        algebraMap F P.integers c * ⟨RatFunc.X, hX⟩ ^ n := by
      apply Subtype.ext
      change algebraMap (Polynomial F) (RatFunc F) (Polynomial.monomial n c) =
        algebraMap F (RatFunc F) c * (RatFunc.X : RatFunc F) ^ n
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
    rw [hsub, map_mul, map_pow, TauCeti.Place.residue_X_adicOfIrreducible_X_sub_C a,
      ← IsLocalRing.ResidueField.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply F P.integers P.ResidueField c,
      Polynomial.eval_monomial, map_mul, map_pow]

/-- **Weil's bound for univariate polynomial additive character sums**: over a finite field `F`, for
any polynomial `f : Polynomial F` of degree `d = f.natDegree ≥ 1` with
`Nat.Coprime f.natDegree (Fintype.card F)` and any nontrivial additive character
`ψ : AddChar F ℂ` (`ψ ≠ 1`),
`‖∑ x : F, ψ (f.eval x)‖ ≤ (f.natDegree - 1) * √(Fintype.card F)`. -/
theorem norm_sum_addChar_eval_le {F : Type*} [Field F] [Fintype F]
    {f : Polynomial F} (hf : 1 ≤ f.natDegree) (hcop : Nat.Coprime f.natDegree (Fintype.card F))
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ‖∑ x : F, ψ (f.eval x)‖ ≤ ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  set p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : CharP F p := ringChar.charP F
  rcases eq_or_lt_of_le hf with hdeg1 | hdeg_gt1
  · obtain ⟨c, rfl, hc⟩ := ExponentialSum.exists_mulShift_traceAddChar_eq p ψ
    have hc0 : c ≠ 0 := hc.mpr hψ
    have hsum_eq : (∑ x : F, (FiniteField.traceAddChar p F).mulShift c (f.eval x)) =
        Polynomial.expSum p F (Polynomial.C c * f) := by
      rw [Polynomial.expSum_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [AddChar.mulShift_apply, Polynomial.eval_mul, Polynomial.eval_C]
    have hdeg_cf : (Polynomial.C c * f).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul hc0, ← hdeg1]
    rw [hsum_eq, Polynomial.expSum_eq_zero_of_natDegree_eq_one p F hdeg_cf, norm_zero, ← hdeg1,
      Nat.cast_one, sub_self, zero_mul]
  · have hnot_dvd : ¬ p ∣ f.natDegree := fun hdvd ↦ by
      obtain ⟨n, _, hcard⟩ := FiniteField.card F p
      have hdvd_card : p ∣ Fintype.card F := hcard ▸ dvd_pow_self p n.ne_zero
      have hg := Nat.dvd_gcd hdvd hdvd_card
      exact hp.1.not_dvd_one (hcop.gcd_eq_one ▸ hg)
    let Pinf : TauCeti.Place F (RatFunc F) := TauCeti.Place.infty F
    let S : Finset (TauCeti.Place F (RatFunc F)) := {Pinf}
    let xF : RatFunc F := algebraMap (Polynomial F) (RatFunc F) f
    have hK : TauCeti.IsFunctionField F (RatFunc F) := TauCeti.IsFunctionField.ratFunc F
    have hord : ∀ P ∈ S, P.ord xF = -(f.natDegree : ℤ) := fun P hP ↦ by
      rw [Finset.mem_singleton.mp hP, TauCeti.Place.ord_infty, RatFunc.intDegree_polynomial]
    have hprime : ∀ P ∈ S, ¬ p ∣ f.natDegree := fun _ _ ↦ hnot_dvd
    have hreg : ∀ P : TauCeti.Place F (RatFunc F), P ∉ S → xF ∈ P.integers := fun P hPS ↦ by
      by_contra hnot
      exact hPS (Finset.mem_singleton.mpr
        (TauCeti.Place.exists_algebraMap_notMem_integers_iff_eq_infty.mp ⟨f, hnot⟩))
    have hbw := ExponentialSum.norm_sum_addChar_placeFieldTraceEval_le p hK
      TauCeti.isIntegrallyClosedIn_ratFunc S (fun _ ↦ f.natDegree)
      ⟨Pinf, Finset.mem_singleton_self Pinf⟩ hord hprime hreg hψ
    let U : Finset (TauCeti.Place F (RatFunc F)) :=
      (TauCeti.finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S)
    have hU_eq : U = Finset.univ.image
        (fun a : F ↦ TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)) := by
      ext P
      simp only [U, S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hdeg, hne⟩ ↦ ?_, fun ⟨a, hEq⟩ ↦ hEq ▸
        ⟨TauCeti.Place.degree_adicOfIrreducible_X_sub_C a,
          TauCeti.Place.adicOfIrreducible_ne_infty _⟩⟩
      rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hdeg with rfl | ⟨a, rfl⟩
      · exact (hne rfl).elim
      · exact ⟨a, rfl⟩
    have hsum_eq : ∑ P ∈ U, (ψ (ExponentialSum.placeFieldTraceEval P xF) : ℂ) =
        ∑ a : F, ψ (f.eval a) := by
      rw [hU_eq, Finset.sum_image (fun a₁ _ a₂ _ h ↦
        TauCeti.Place.adicOfIrreducible_X_sub_C_injective h)]
      refine Finset.sum_congr rfl fun a _ ↦ congrArg (fun c : F ↦ (ψ c : ℂ)) ?_
      set Pa := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
      have hmem : xF ∈ Pa.integers :=
        hreg Pa (Finset.mem_singleton.not.mpr (TauCeti.Place.adicOfIrreducible_ne_infty _))
      exact ExponentialSum.placeFieldTraceEval_eq_of_degree_eq_one
        (TauCeti.Place.degree_adicOfIrreducible_X_sub_C a) hmem (f.eval a)
        (residue_algebraMap_adicOfIrreducible_X_sub_C f a)
    rw [show (TauCeti.finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S) = U from rfl,
      hsum_eq, TauCeti.genus_ratFunc, Finset.sum_singleton, TauCeti.Place.degree_infty,
      Nat.card_eq_fintype_card] at hbw
    refine hbw.trans_eq ?_
    push_cast
    ring

end WeilPolynomialBound

end QuadraticSubspaceGraph

end Papers.arxiv_2605_21866
