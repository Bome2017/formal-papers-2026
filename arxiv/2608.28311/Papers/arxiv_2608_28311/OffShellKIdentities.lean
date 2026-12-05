module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng-Hong Lai, Jen-Chi Lee, Yi Yang,
   "Scattering Equations as the lowest order K-identities in the calculation of Stringy Scaling
   of Hard String Scattering Amplitudes", arXiv:2608.28311 (v2),
   https://arxiv.org/abs/2608.28311v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_28311/README.md.
-/

public import Papers.arxiv_2608_28311.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Off-Shell and On-Shell n-Point K-Identities and Saddle-Point Potentials

Formalizes Sections 2 and 3 of `arXiv:2608.28311v2` (`DK_identity_fixed__1_.tex`, lines 163–319)
under standard Lean axioms:

- Partial-fraction identity and algebraic expansion of `kIdentityLHS` (Eq. `\ref{nkk}`),
- The linear off-shell `n`-point `K`-identity relating `I_p` to `ℰ_i` (Eq. `\ref{equ}`), its
  on-shell vanishing (Eq. `\ref{KI}`), and its matrix form (including `n = 5`),
- Partial derivatives of the real saddle-point potentials `saddlePotential`,
  `saddlePotentialOrdered`, and `saddlePotentialGF` (Eqs. `\ref{f}`, (2.2), (2.3)),
- Explicit `4`-point hard-scattering-limit kinematics on `lorentzBilinReal`, Mandelstam
  invariants, gauge-fixed saddle point `x₂ = (1 - τ)⁻¹`, and verification of Eq. `\ref{aaa}`.
-/

public section

namespace Papers.arxiv_2608_28311

section OffShellKIdentities

open scoped Matrix

/-- Partial-fraction identity for pairwise distinct elements `a`, `b`, `c` of a field `𝕜`:
`1 / ((a - c) * (b - c)) = 1 / ((a - c) * (b - a)) + 1 / ((b - c) * (a - b))`. -/
theorem partial_fraction_sub {𝕜 : Type*} [Field 𝕜] {a b c : 𝕜}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    1 / ((a - c) * (b - c)) =
      1 / ((a - c) * (b - a)) + 1 / ((b - c) * (a - b)) := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hba' : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hac' : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hbc' : b - c ≠ 0 := sub_ne_zero.mpr hbc
  field_simp
  ring

private theorem sum_pairs_symm {𝕜 : Type*} [Field 𝕜] {n : ℕ} (S : Finset (Fin n))
    (f : Fin n → Fin n → 𝕜) (hf : ∀ i j, f i j = f j i) :
    (∑ i ∈ S, ∑ j ∈ S, f i j) =
      (∑ i ∈ S, f i i) + ∑ i ∈ S, ∑ j ∈ (Finset.Iio i).filter (· ∈ S), 2 * f i j := by
  let P := S ×ˢ S
  have hP : (∑ i ∈ S, ∑ j ∈ S, f i j) = ∑ p ∈ P, f p.1 p.2 := by
    rw [Finset.sum_product']
  rw [hP, ← Finset.sum_filter_add_sum_filter_not P (fun p ↦ p.1 = p.2)]
  have hdiag : (∑ p ∈ P.filter (fun p ↦ p.1 = p.2), f p.1 p.2) = ∑ i ∈ S, f i i := by
    symm
    refine Finset.sum_bij (fun i _ ↦ (i, i)) ?_ ?_ ?_ ?_
    · intro i hi
      simp [P, hi]
    · intro i₁ _ i₂ _ h
      exact (Prod.ext_iff.mp h).1
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, P] at hp
      exact ⟨p.1, hp.1.1, Prod.ext rfl hp.2⟩
    · intro i _
      rfl
  have hoff :
      (∑ p ∈ P.filter (fun p ↦ ¬p.1 = p.2), f p.1 p.2) =
        ∑ i ∈ S, ∑ j ∈ (Finset.Iio i).filter (· ∈ S), 2 * f i j := by
    rw [← Finset.sum_filter_add_sum_filter_not (P.filter (fun p ↦ ¬p.1 = p.2))
      (fun p ↦ p.2 < p.1)]
    have hlt :
        (∑ p ∈ (P.filter (fun p ↦ ¬p.1 = p.2)).filter (fun p ↦ p.2 < p.1), f p.1 p.2) =
          ∑ i ∈ S, ∑ j ∈ (Finset.Iio i).filter (· ∈ S), f i j := by
      rw [Finset.sum_sigma' S (fun i ↦ (Finset.Iio i).filter (· ∈ S)) (fun i j ↦ f i j)]
      refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨i, j⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sigma, Finset.mem_Iio, P]
          at hp ⊢
        exact ⟨hp.1.1.1, hp.2, hp.1.1.2⟩
      · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
        cases h
        rfl
      · rintro ⟨i, j⟩ hq
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Iio] at hq
        refine ⟨(i, j), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, P]
        exact ⟨⟨⟨hq.1, hq.2.2⟩, ne_of_gt hq.2.1⟩, hq.2.1⟩
      · rintro ⟨i, j⟩ _
        rfl
    have hgt :
        (∑ p ∈ (P.filter (fun p ↦ ¬p.1 = p.2)).filter (fun p ↦ ¬p.2 < p.1), f p.1 p.2) =
          ∑ i ∈ S, ∑ j ∈ (Finset.Iio i).filter (· ∈ S), f i j := by
      rw [← hlt]
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · rintro ⟨i, j⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, P] at hp ⊢
        rcases hp with ⟨⟨⟨hi, hj⟩, hne⟩, hnot⟩
        exact ⟨⟨⟨hj, hi⟩, Ne.symm hne⟩, lt_of_le_of_ne (not_lt.mp hnot) hne⟩
      · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
        rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
        exact Prod.ext h2 h1
      · rintro ⟨i, j⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, P] at hp
        rcases hp with ⟨⟨⟨hi, hj⟩, hne⟩, hji⟩
        refine ⟨(j, i), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, P, not_lt]
        exact ⟨⟨⟨hj, hi⟩, Ne.symm hne⟩, le_of_lt hji⟩
      · rintro ⟨i, j⟩ _
        exact hf i j
    rw [hlt, hgt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdiag, hoff]

/-- General expansion of `kIdentityLHS B k x p` for a symmetric bilinear form `B` into
diagonal `(x_i - x_p)^{-2}` terms, ordered off-diagonal pair terms (`j < i`), and coupling
terms with `k p`. -/
theorem kIdentityLHS_eq_sum_pairs {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {n : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm)
    (k : Fin n → V) (x : Fin n → 𝕜) (p : Fin n) :
    kIdentityLHS B k x p =
      (∑ i with i ≠ p, B (k i) (k i) / (x i - x p) ^ 2) +
        (∑ i with i ≠ p, ∑ j ∈ (Finset.Iio i).filter (· ≠ p),
          (2 * B (k i) (k j)) / ((x i - x p) * (x j - x p))) -
        ∑ i with i ≠ p, (2 * B (k i) (k p)) / (x i - x p) ^ 2 := by
  let S : Finset (Fin n) := Finset.univ.filter (· ≠ p)
  have hk_quad :
      B (kVec k x p) (kVec k x p) =
        ∑ i ∈ S, ∑ j ∈ S, B (k i) (k j) / ((x i - x p) * (x j - x p)) := by
    rw [kVec_def, LinearMap.map_neg₂, map_neg, neg_neg, LinearMap.map_sum₂]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]
    field_simp
  have hf_symm :
      ∀ i j, B (k i) (k j) / ((x i - x p) * (x j - x p)) =
        B (k j) (k i) / ((x j - x p) * (x i - x p)) := by
    intro i j
    rw [hB.eq (k i) (k j), mul_comm (x i - x p) (x j - x p)]
  have hsplit := sum_pairs_symm S (fun i j ↦ B (k i) (k j) / ((x i - x p) * (x j - x p)))
    hf_symm
  have hfilter :
      ∀ i : Fin n, (Finset.Iio i).filter (· ∈ S) = (Finset.Iio i).filter (· ≠ p) := by
    intro i
    ext j
    simp [S]
  have hdk :
      2 * B (k p) (dkVec k x p) = -∑ i ∈ S, (2 * B (k i) (k p)) / (x i - x p) ^ 2 := by
    rw [dkVec_def, map_neg, map_sum, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul, smul_eq_mul, hB.eq (k p) (k i), div_eq_mul_inv]
    ring
  rw [kIdentityLHS_def, hk_quad, hsplit, hdk, ← sub_eq_add_neg]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hfilter i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Expansion of `kIdentityLHS B k x p` under the massless condition `B (k i) (k i) = 0`
(Eq. `\ref{nkk}`). -/
theorem kIdentityLHS_eq_sum_pairs_massless {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {n : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm)
    {k : Fin n → V} (hk : ∀ i, B (k i) (k i) = 0) (x : Fin n → 𝕜) (p : Fin n) :
    kIdentityLHS B k x p =
      (∑ i with i ≠ p, ∑ j ∈ (Finset.Iio i).filter (· ≠ p),
        (2 * B (k i) (k j)) / ((x i - x p) * (x j - x p))) -
        ∑ i with i ≠ p, (2 * B (k i) (k p)) / (x i - x p) ^ 2 := by
  rw [kIdentityLHS_eq_sum_pairs hB k x p]
  simp [hk]

private theorem sum_offDiag_split {𝕜 : Type*} [Field 𝕜] {n : ℕ} (S : Finset (Fin n))
    (g : Fin n → Fin n → 𝕜) :
    (∑ i ∈ S, ∑ j ∈ (Finset.Iio i).filter (· ∈ S), (g i j + g j i)) =
      ∑ i ∈ S, ∑ j ∈ S.filter (· ≠ i), g i j := by
  have hsplit :
      ∀ i ∈ S, (∑ j ∈ S.filter (· ≠ i), g i j) =
        (∑ j ∈ (Finset.Iio i).filter (· ∈ S), g i j) +
          ∑ j ∈ (Finset.Ioi i).filter (· ∈ S), g i j := by
    intro i _
    rw [← Finset.sum_filter_add_sum_filter_not (S.filter (· ≠ i)) (· < i)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_filter, Finset.mem_Iio]
      exact ⟨fun ⟨⟨hj, _⟩, hji⟩ ↦ ⟨hji, hj⟩, fun ⟨hji, hj⟩ ↦ ⟨⟨hj, ne_of_lt hji⟩, hji⟩⟩
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ioi]
      constructor
      · rintro ⟨⟨hj, hne⟩, hnot⟩
        exact ⟨lt_of_le_of_ne (not_lt.mp hnot) hne.symm, hj⟩
      · rintro ⟨hij, hj⟩
        exact ⟨⟨hj, ne_of_gt hij⟩, not_lt_of_gt hij⟩
  have h1 :
      (∑ i ∈ S, ∑ j ∈ (Finset.Iio i).filter (· ∈ S), (g i j + g j i)) =
        (∑ i ∈ S, ∑ j ∈ (Finset.Iio i).filter (· ∈ S), g i j) +
          ∑ i ∈ S, ∑ j ∈ (Finset.Iio i).filter (· ∈ S), g j i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_add_distrib]
  have h2 :
      (∑ i ∈ S, ∑ j ∈ (Finset.Iio i).filter (· ∈ S), g j i) =
        ∑ i ∈ S, ∑ j ∈ (Finset.Ioi i).filter (· ∈ S), g i j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ ↦ ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Iio, Finset.mem_Ioi] at hq ⊢
      exact ⟨hq.2.2, hq.2.1, hq.1⟩
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      cases h
      rfl
    · rintro ⟨i, j⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioi] at hq
      exact ⟨⟨j, i⟩, by simp [hq.1, hq.2.1, hq.2.2], rfl⟩
    · rintro ⟨i, j⟩ _
      rfl
  rw [h1, h2, ← Finset.sum_add_distrib]
  symm
  refine Finset.sum_congr rfl fun i hi ↦ hsplit i hi

/-- Off-shell `n`-point `K`-identity (Eq. `\ref{equ}`): for any symmetric bilinear form `B`,
massless momenta `k`, and pairwise distinct worldsheet coordinates `x`,
`I_p = ∑_{i ≠ p} (2 / (x_p - x_i)) ℰ_i`. -/
theorem offShell_kIdentity_eq {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    {n : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) {k : Fin n → V}
    (hk : ∀ i, B (k i) (k i) = 0) {x : Fin n → 𝕜} (hx : Function.Injective x) (p : Fin n) :
    kIdentityLHS B k x p = ∑ i with i ≠ p, (2 / (x p - x i)) * scatteringEq B k x i := by
  let S : Finset (Fin n) := Finset.univ.filter (· ≠ p)
  let g : Fin n → Fin n → 𝕜 := fun i j ↦ (2 * B (k i) (k j)) / ((x i - x p) * (x j - x i))
  rw [kIdentityLHS_eq_sum_pairs_massless hB hk x p]
  have hpairs :
      (∑ i ∈ S, ∑ j ∈ (Finset.Iio i).filter (· ≠ p),
        (2 * B (k i) (k j)) / ((x i - x p) * (x j - x p))) =
        ∑ i ∈ S, ∑ j ∈ (Finset.Iio i).filter (· ∈ S), (g i j + g j i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hfilt : (Finset.Iio i).filter (· ≠ p) = (Finset.Iio i).filter (· ∈ S) := by
      ext j
      simp [S]
    rw [hfilt]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_univ, true_and, S] at hi hj
    have hpf := partial_fraction_sub (hx.ne (ne_of_gt hj.1)) (hx.ne hi) (hx.ne hj.2)
    have hmul := congrArg (fun t ↦ (2 * B (k i) (k j)) * t) hpf
    dsimp only [g]
    rw [hB.eq (k j) (k i)]
    calc
      (2 * B (k i) (k j)) / ((x i - x p) * (x j - x p))
          = (2 * B (k i) (k j)) * (1 / ((x i - x p) * (x j - x p))) := by ring
      _ = (2 * B (k i) (k j)) *
            (1 / ((x i - x p) * (x j - x i)) + 1 / ((x j - x p) * (x i - x j))) := hmul
      _ = (2 * B (k i) (k j)) / ((x i - x p) * (x j - x i)) +
            (2 * B (k i) (k j)) / ((x j - x p) * (x i - x j)) := by ring
  have hdiag :
      (-∑ i ∈ S, (2 * B (k i) (k p)) / (x i - x p) ^ 2) = ∑ i ∈ S, g i p := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [g]
    have hxp : x p - x i = -(x i - x p) := by ring
    rw [hxp, div_eq_mul_inv, div_eq_mul_inv, mul_neg, inv_neg]
    ring
  rw [show (∑ i with i ≠ p, ∑ j ∈ (Finset.Iio i).filter (· ≠ p),
      (2 * B (k i) (k j)) / ((x i - x p) * (x j - x p))) =
      ∑ i ∈ S, ∑ j ∈ (Finset.Iio i).filter (· ≠ p),
        (2 * B (k i) (k j)) / ((x i - x p) * (x j - x p)) from rfl]
  rw [hpairs, sum_offDiag_split S g, sub_eq_add_neg, hdiag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hip : i ≠ p := (Finset.mem_filter.mp hi).2
  have hset : insert p (S.filter (· ≠ i)) = Finset.univ.filter (· ≠ i) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · rintro (rfl | ⟨_, hji⟩)
      · exact hip.symm
      · exact hji
    · intro hji
      by_cases hjp : j = p
      · exact Or.inl hjp
      · exact Or.inr ⟨hjp, hji⟩
  have hp_not_mem : p ∉ S.filter (· ≠ i) := by
    simp [S]
  rw [add_comm, ← Finset.sum_insert hp_not_mem, hset]
  rw [scatteringEq_eq_sum hB k x i, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [g]
  rw [mandelstam_apply, hB.eq (k j) (k i)]
  have hxp : x p - x i = -(x i - x p) := by ring
  rw [hxp]
  simp only [div_eq_mul_inv, mul_inv, inv_neg]
  ring

/-- On-shell `n`-point `K`-identity (Eq. `\ref{KI}`): at any solution of the scattering
equations `ℰ_i = 0`, all `I_p = K_p · K_p + 2 k_p · ∂_p K_p` vanish. -/
theorem onShell_kIdentity {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    {n : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) {k : Fin n → V}
    (hk : ∀ i, B (k i) (k i) = 0) {x : Fin n → 𝕜} (hx : Function.Injective x)
    (hspe : ∀ i, scatteringEq B k x i = 0) (p : Fin n) :
    kIdentityLHS B k x p = 0 := by
  rw [offShell_kIdentity_eq hB hk hx p]
  simp [hspe]

/-- Matrix form of the off-shell `n`-point `K`-identity: `I = -2 M ℰ` where
`M_{p i} = (x_i - x_p)⁻¹` for `i ≠ p` and `0` on the diagonal. -/
theorem offShell_kIdentity_matrix {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {n : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) {k : Fin n → V}
    (hk : ∀ i, B (k i) (k i) = 0) {x : Fin n → 𝕜} (hx : Function.Injective x) :
    kIdentityLHS B k x = (-2 : 𝕜) • (offShellMatrix x *ᵥ scatteringEq B k x) := by
  ext p
  rw [offShell_kIdentity_eq hB hk hx p, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [offShellMatrix_apply]
  by_cases hip : i = p
  · simp [hip]
  · simp only [hip, ↓reduceIte, ne_eq, not_false_eq_true]
    have hsub : -(x i - x p) = x p - x i := by ring
    rw [div_eq_mul_inv, ← hsub, inv_neg]
    ring

/-- Explicit `5 × 5` entries of `offShellMatrix` (Section 3 display equation). -/
theorem offShellMatrix_five_eq {𝕜 : Type*} [Field 𝕜] (x : Fin 5 → 𝕜) :
    offShellMatrix x = Matrix.of
      ![![0, (x 1 - x 0)⁻¹, (x 2 - x 0)⁻¹, (x 3 - x 0)⁻¹, (x 4 - x 0)⁻¹],
        ![(x 0 - x 1)⁻¹, 0, (x 2 - x 1)⁻¹, (x 3 - x 1)⁻¹, (x 4 - x 1)⁻¹],
        ![(x 0 - x 2)⁻¹, (x 1 - x 2)⁻¹, 0, (x 3 - x 2)⁻¹, (x 4 - x 2)⁻¹],
        ![(x 0 - x 3)⁻¹, (x 1 - x 3)⁻¹, (x 2 - x 3)⁻¹, 0, (x 4 - x 3)⁻¹],
        ![(x 0 - x 4)⁻¹, (x 1 - x 4)⁻¹, (x 2 - x 4)⁻¹, (x 3 - x 4)⁻¹, 0]] := by
  ext i j
  rw [offShellMatrix_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Matrix form of the off-shell `5`-point `K`-identity (Section 3 display equation). -/
theorem offShell_kIdentity_matrix_five {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) {k : Fin 5 → V}
    (hk : ∀ i, B (k i) (k i) = 0) {x : Fin 5 → 𝕜} (hx : Function.Injective x) :
    kIdentityLHS B k x = (-2 : 𝕜) • (offShellMatrix x *ᵥ scatteringEq B k x) :=
  offShell_kIdentity_matrix hB hk hx

end OffShellKIdentities

section SaddlePotentialDerivatives

private theorem hasDerivAt_saddleSum_coord {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (k : Fin n → V) (hn : 2 ≤ n)
    {x : Fin n → ℝ} (S : Finset (Fin n)) (hS : ∀ i ∈ S, ∀ j : Fin n, j < i → j ∈ S)
    (hx : Set.InjOn x (S : Set (Fin n))) {p : Fin n} (hpS : p ∈ S) :
    HasDerivAt
      (fun t ↦ -∑ i ∈ S, ∑ j ∈ Finset.Iio i,
        (B (k i) (k j) / saddleLambda B k hn) *
          Real.log |Function.update x p t i - Function.update x p t j|)
      (-(B (k p) (-∑ i ∈ S with i ≠ p, (x i - x p)⁻¹ • k i)) / saddleLambda B k hn)
      (x p) := by
  let Λ := saddleLambda B k hn
  let g : Fin n → Fin n → ℝ → ℝ := fun i j t ↦
    (B (k i) (k j) / Λ) * Real.log (Function.update x p t i - Function.update x p t j)
  let g' : Fin n → Fin n → ℝ := fun i j ↦
    if i = p then -(B (k p) (k j) / Λ) * (x j - x p)⁻¹
    else if j = p then -(B (k p) (k i) / Λ) * (x i - x p)⁻¹
    else 0
  have hfun :
      (fun t ↦ -∑ i ∈ S, ∑ j ∈ Finset.Iio i,
        (B (k i) (k j) / Λ) *
          Real.log |Function.update x p t i - Function.update x p t j|) =
        fun t ↦ -∑ i ∈ S, ∑ j ∈ Finset.Iio i, g i j t := by
    ext t
    simp only [g, Real.log_abs]
  have hterm :
      ∀ i ∈ S, ∀ j ∈ Finset.Iio i, HasDerivAt (g i j) (g' i j) (x p) := by
    intro i hi j hj
    have hji : j < i := Finset.mem_Iio.mp hj
    have hjS : j ∈ S := hS i hi j hji
    have hne : j ≠ i := ne_of_lt hji
    by_cases hip : i = p
    · subst hip
      have hupdate : ∀ t, Function.update x i t i - Function.update x i t j = t - x j := by
        intro t
        rw [Function.update_self, Function.update_of_ne hne]
      have hdiff : HasDerivAt (fun t ↦ t - x j) 1 (x i) :=
        (hasDerivAt_id' (x i)).sub_const (x j)
      have hnz : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne hi hjS hne.symm)
      have hlog := (hdiff.log hnz).const_mul (B (k i) (k j) / Λ)
      have hderiv_eq : (B (k i) (k j) / Λ) * (1 / (x i - x j)) = g' i j := by
        simp only [g', ↓reduceIte]
        rw [one_div, ← neg_sub (x j) (x i), inv_neg]
        ring
      rw [hderiv_eq] at hlog
      simpa only [g, hupdate] using hlog
    · by_cases hjp : j = p
      · subst hjp
        have hupdate : ∀ t, Function.update x j t i - Function.update x j t j = x i - t := by
          intro t
          rw [Function.update_self, Function.update_of_ne hne.symm]
        have hdiff : HasDerivAt (fun t ↦ x i - t) (-1) (x j) :=
          (hasDerivAt_id' (x j)).const_sub (x i)
        have hnz : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne hi hjS hne.symm)
        have hlog := (hdiff.log hnz).const_mul (B (k i) (k j) / Λ)
        have hderiv_eq : (B (k i) (k j) / Λ) * (-1 / (x i - x j)) = g' i j := by
          simp only [g', ite_eq_right hip, ↓reduceIte]
          rw [hB.eq (k i) (k j), neg_div, one_div]
          ring
        rw [hderiv_eq] at hlog
        simpa only [g, hupdate] using hlog
      · have hconst : ∀ t, Function.update x p t i - Function.update x p t j = x i - x j := by
          intro t
          rw [Function.update_of_ne hip, Function.update_of_ne hjp]
        have hderiv_eq : g' i j = 0 := by
          simp [g', hip, hjp]
        rw [hderiv_eq]
        simpa only [g, hconst] using
          hasDerivAt_const (x p) ((B (k i) (k j) / Λ) * Real.log (x i - x j))
  have hsum :
      HasDerivAt (fun t ↦ -∑ i ∈ S, ∑ j ∈ Finset.Iio i, g i j t)
        (-∑ i ∈ S, ∑ j ∈ Finset.Iio i, g' i j) (x p) :=
    (HasDerivAt.fun_sum fun i hi ↦ HasDerivAt.fun_sum fun j hj ↦ hterm i hi j hj).fun_neg
  have hval :
      (-∑ i ∈ S, ∑ j ∈ Finset.Iio i, g' i j) =
        -(B (k p) (-∑ i ∈ S with i ≠ p, (x i - x p)⁻¹ • k i)) / Λ := by
    have hsplit_p :
        (∑ i ∈ S, ∑ j ∈ Finset.Iio i, g' i j) =
          (∑ j ∈ Finset.Iio p, g' p j) + ∑ i ∈ S.erase p, ∑ j ∈ Finset.Iio i, g' i j := by
      rw [← Finset.add_sum_erase S (fun i ↦ ∑ j ∈ Finset.Iio i, g' i j) hpS]
    have h1 :
        (∑ j ∈ Finset.Iio p, g' p j) =
          ∑ j ∈ (S.erase p).filter (· < p), -(B (k p) (k j) / Λ) * (x j - x p)⁻¹ := by
      have hset : Finset.Iio p = (S.erase p).filter (· < p) := by
        ext j
        simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun hjp ↦ ⟨⟨ne_of_lt hjp, hS p hpS j hjp⟩, hjp⟩, fun ⟨_, hjp⟩ ↦ hjp⟩
      rw [hset]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [g']
    have h2 :
        (∑ i ∈ S.erase p, ∑ j ∈ Finset.Iio i, g' i j) =
          ∑ i ∈ (S.erase p).filter (p < ·), -(B (k p) (k i) / Λ) * (x i - x p)⁻¹ := by
      rw [← Finset.sum_filter_add_sum_filter_not (S.erase p) (p < ·)]
      have hgt :
          (∑ i ∈ (S.erase p).filter (p < ·), ∑ j ∈ Finset.Iio i, g' i j) =
            ∑ i ∈ (S.erase p).filter (p < ·), -(B (k p) (k i) / Λ) * (x i - x p)⁻¹ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_erase] at hi
        rw [Finset.sum_eq_single p]
        · simp [g', hi.1.1]
        · intro j _ hjp
          simp [g', hi.1.1, hjp]
        · intro hnot
          exact absurd (Finset.mem_Iio.mpr hi.2) hnot
      have hle :
          (∑ i ∈ (S.erase p).filter (fun i ↦ ¬p < i), ∑ j ∈ Finset.Iio i, g' i j) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_erase] at hi
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjp : j ≠ p := by
          intro hEq
          subst hEq
          exact hi.2 (Finset.mem_Iio.mp hj)
        simp [g', hi.1.1, hjp]
      rw [hgt, hle, add_zero]
    have hcomb :
        (∑ j ∈ (S.erase p).filter (· < p), -(B (k p) (k j) / Λ) * (x j - x p)⁻¹) +
          (∑ i ∈ (S.erase p).filter (p < ·), -(B (k p) (k i) / Λ) * (x i - x p)⁻¹) =
          ∑ i ∈ S with i ≠ p, -(B (k p) (k i) / Λ) * (x i - x p)⁻¹ := by
      have hset : S.erase p = S.filter (· ≠ p) := by
        ext i
        simp [Finset.mem_erase, and_comm]
      rw [← hset]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not (S.erase p) (· < p)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hne, hi⟩, hnot⟩
        exact ⟨⟨hne, hi⟩, lt_of_le_of_ne (not_lt.mp hnot) hne.symm⟩
      · rintro ⟨⟨hne, hi⟩, hpi⟩
        exact ⟨⟨hne, hi⟩, not_lt_of_gt hpi⟩
    rw [hsplit_p, h1, h2, hcomb, ← Finset.sum_neg_distrib, map_neg, map_sum, neg_neg,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul, smul_eq_mul]
    ring
  rw [← hfun, hval] at hsum
  exact hsum

/-- Coordinate partial derivative of the real saddle-point potential `saddlePotential`
(Section 2, Eq. `\ref{f}`): `∂_{x_p} f(x) = -ℰ_p / Λ`. -/
theorem hasDerivAt_saddlePotential_coord {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (k : Fin n → V) (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : Function.Injective x) (p : Fin n) :
    HasDerivAt (fun t ↦ saddlePotential B k hn (Function.update x p t))
      (-(scatteringEq B k x p) / saddleLambda B k hn) (x p) := by
  have h := hasDerivAt_saddleSum_coord hB k hn Finset.univ (fun _ _ _ _ ↦ Finset.mem_univ _)
    hx.injOn (Finset.mem_univ p)
  have hfun :
      (fun t ↦ saddlePotential B k hn (Function.update x p t)) =
        fun t ↦ -∑ i ∈ Finset.univ, ∑ j ∈ Finset.Iio i,
          (B (k i) (k j) / saddleLambda B k hn) *
            Real.log |Function.update x p t i - Function.update x p t j| := by
    ext t
    rw [saddlePotential_def]
  have hderiv :
      -(B (k p) (-∑ i ∈ Finset.univ with i ≠ p, (x i - x p)⁻¹ • k i)) / saddleLambda B k hn =
        -(scatteringEq B k x p) / saddleLambda B k hn := by
    rw [scatteringEq_def, kVec_def]
  rw [← hfun, hderiv] at h
  exact h

/-- Equivalence between critical points of `saddlePotential` in coordinate `p` and the
`p`-th scattering equation `ℰ_p = 0` when `Λ ≠ 0` (Section 2). -/
theorem saddlePotential_crit_iff_scatteringEq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (k : Fin n → V) (hn : 2 ≤ n)
    (hΛ : saddleLambda B k hn ≠ 0) {x : Fin n → ℝ} (hx : Function.Injective x) (p : Fin n) :
    deriv (fun t ↦ saddlePotential B k hn (Function.update x p t)) (x p) = 0 ↔
      scatteringEq B k x p = 0 := by
  rw [(hasDerivAt_saddlePotential_coord hB k hn hx p).deriv, div_eq_zero_iff, neg_eq_zero]
  simp [hΛ]

/-- Coordinate partial derivative of the ordered saddle-point potential `saddlePotentialOrdered`
for strictly increasing coordinates `x`. -/
theorem hasDerivAt_saddlePotentialOrdered_coord {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (k : Fin n → V) (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : StrictMono x) (p : Fin n) :
    HasDerivAt (fun t ↦ saddlePotentialOrdered B k hn (Function.update x p t))
      (-(scatteringEq B k x p) / saddleLambda B k hn) (x p) := by
  have h := hasDerivAt_saddlePotential_coord hB k hn hx.injective p
  have hfun :
      (fun t ↦ saddlePotentialOrdered B k hn (Function.update x p t)) =
        fun t ↦ saddlePotential B k hn (Function.update x p t) := by
    ext t
    rw [saddlePotentialOrdered_def, saddlePotential_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.log_abs]
  rw [hfun]
  exact h

/-- Coordinate partial derivative of the gauge-fixed saddle-point potential `saddlePotentialGF`
for `p.val < n - 1` (Section 2, lines 180–186). -/
theorem hasDerivAt_saddlePotentialGF_coord {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (k : Fin n → V) (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : Set.InjOn x {i : Fin n | i.val < n - 1}) {p : Fin n}
    (hp : p.val < n - 1) :
    HasDerivAt (fun t ↦ saddlePotentialGF B k hn (Function.update x p t))
      (-(B (k p) (-∑ i ∈ Finset.Iio (⟨n - 1, by omega⟩ : Fin n) with i ≠ p,
        (x i - x p)⁻¹ • k i)) / saddleLambda B k hn) (x p) := by
  let m : Fin n := ⟨n - 1, by omega⟩
  have hS : ∀ i ∈ Finset.Iio m, ∀ j : Fin n, j < i → j ∈ Finset.Iio m := by
    intro i hi j hji
    exact Finset.mem_Iio.mpr (lt_trans hji (Finset.mem_Iio.mp hi))
  have hcoe : (↑(Finset.Iio m) : Set (Fin n)) = {i : Fin n | i.val < n - 1} := by
    ext i
    simp [m, Fin.lt_def]
  have hx' : Set.InjOn x (↑(Finset.Iio m) : Set (Fin n)) := by
    simpa only [hcoe] using hx
  have hpS : p ∈ Finset.Iio m := Finset.mem_Iio.mpr (by simpa [m, Fin.lt_def] using hp)
  have h := hasDerivAt_saddleSum_coord hB k hn (Finset.Iio m) hS hx' hpS
  have hfun :
      (fun t ↦ saddlePotentialGF B k hn (Function.update x p t)) =
        fun t ↦ -∑ i ∈ Finset.Iio m, ∑ j ∈ Finset.Iio i,
          (B (k i) (k j) / saddleLambda B k hn) *
            Real.log |Function.update x p t i - Function.update x p t j| := by
    ext t
    rw [saddlePotentialGF_def]
  rw [← hfun] at h
  exact h

end SaddlePotentialDerivatives

section FourPointHSL

/-- Explicit `4`-point momenta in the hard scattering limit (Section 3, lines 203–208). -/
noncomputable def fourPointHSLMomenta (E φ : ℝ) : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 2) :=
  ![(E, (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-E, 0]),
    (E, (EuclideanSpace.equiv (Fin 2) ℝ).symm ![E, 0]),
    (-E, (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-E * Real.cos φ, -E * Real.sin φ]),
    (-E, (EuclideanSpace.equiv (Fin 2) ℝ).symm ![E * Real.cos φ, E * Real.sin φ])]

theorem fourPointHSLMomenta_def (E φ : ℝ) :
    fourPointHSLMomenta E φ =
      ![(E, (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-E, 0]),
        (E, (EuclideanSpace.equiv (Fin 2) ℝ).symm ![E, 0]),
        (-E, (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-E * Real.cos φ, -E * Real.sin φ]),
        (-E, (EuclideanSpace.equiv (Fin 2) ℝ).symm ![E * Real.cos φ, E * Real.sin φ])] := by
  rw [fourPointHSLMomenta]

@[simp]
theorem fourPointHSLMomenta_zero (E φ : ℝ) :
    fourPointHSLMomenta E φ 0 = (E, (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-E, 0]) := by
  rw [fourPointHSLMomenta_def]
  rfl

@[simp]
theorem fourPointHSLMomenta_one (E φ : ℝ) :
    fourPointHSLMomenta E φ 1 = (E, (EuclideanSpace.equiv (Fin 2) ℝ).symm ![E, 0]) := by
  rw [fourPointHSLMomenta_def]
  rfl

@[simp]
theorem fourPointHSLMomenta_two (E φ : ℝ) :
    fourPointHSLMomenta E φ 2 =
      (-E, (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-E * Real.cos φ, -E * Real.sin φ]) := by
  rw [fourPointHSLMomenta_def]
  rfl

@[simp]
theorem fourPointHSLMomenta_three (E φ : ℝ) :
    fourPointHSLMomenta E φ 3 =
      (-E, (EuclideanSpace.equiv (Fin 2) ℝ).symm ![E * Real.cos φ, E * Real.sin φ]) := by
  rw [fourPointHSLMomenta_def]
  rfl

/-- Total momentum conservation for the `4`-point HSL kinematics: `k_0 + k_1 + k_2 + k_3 = 0`. -/
theorem fourPointHSLMomenta_sum_eq_zero (E φ : ℝ) :
    ∑ i : Fin 4, fourPointHSLMomenta E φ i = 0 := by
  rw [Fin.sum_univ_four]
  simp only [fourPointHSLMomenta_zero, fourPointHSLMomenta_one, fourPointHSLMomenta_two,
    fourPointHSLMomenta_three]
  ext
  · simp
  · simp only [Prod.snd_add, Prod.snd_zero, PiLp.add_apply, PiLp.zero_apply]
    rename_i j
    fin_cases j <;> simp

/-- Massless condition for the `4`-point HSL momenta under `lorentzBilinReal`. -/
theorem fourPointHSLMomenta_null (E φ : ℝ) (i : Fin 4) :
    lorentzBilinReal (EuclideanSpace ℝ (Fin 2))
      (fourPointHSLMomenta E φ i) (fourPointHSLMomenta E φ i) = 0 := by
  rw [← minkowskiBilin_real_eq_lorentzBilinReal, minkowskiBilin_apply, Fin.sum_univ_two]
  fin_cases i
  · simp [EuclideanSpace.equiv]
  · simp [EuclideanSpace.equiv]
  · simp only [Fin.reduceFinMk, fourPointHSLMomenta_two, EuclideanSpace.equiv,
      PiLp.continuousLinearEquiv_symm_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    nlinarith
  · simp only [Fin.reduceFinMk, fourPointHSLMomenta_three, EuclideanSpace.equiv,
      PiLp.continuousLinearEquiv_symm_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    nlinarith

/-- Dimensionless scattering-angle parameter `τ = sin²(φ / 2)` (line 213). -/
noncomputable def fourPointTau (φ : ℝ) : ℝ :=
  Real.sin (φ / 2) ^ 2

theorem fourPointTau_def (φ : ℝ) :
    fourPointTau φ = Real.sin (φ / 2) ^ 2 := by
  rw [fourPointTau]

private theorem one_sub_cos_eq_two_tau (φ : ℝ) :
    1 - Real.cos φ = 2 * fourPointTau φ := by
  rw [fourPointTau_def]
  have h := Real.cos_two_mul (φ / 2)
  have h2 : 2 * (φ / 2) = φ := by ring
  rw [h2] at h
  have hsq := Real.cos_sq_add_sin_sq (φ / 2)
  linarith

/-- Mandelstam invariant `k_0 · k_1 = -2 E²`. -/
theorem fourPointHSL_mandelstam_01 (E φ : ℝ) :
    lorentzBilinReal (EuclideanSpace ℝ (Fin 2))
      (fourPointHSLMomenta E φ 0) (fourPointHSLMomenta E φ 1) = -2 * E ^ 2 := by
  rw [← minkowskiBilin_real_eq_lorentzBilinReal, minkowskiBilin_apply, Fin.sum_univ_two]
  simp [EuclideanSpace.equiv]
  ring

/-- Mandelstam invariant `k_1 · k_2 = 2 E² τ`. -/
theorem fourPointHSL_mandelstam_12 (E φ : ℝ) :
    lorentzBilinReal (EuclideanSpace ℝ (Fin 2))
      (fourPointHSLMomenta E φ 1) (fourPointHSLMomenta E φ 2) = 2 * E ^ 2 * fourPointTau φ := by
  rw [← minkowskiBilin_real_eq_lorentzBilinReal, minkowskiBilin_apply, Fin.sum_univ_two]
  have hcos := one_sub_cos_eq_two_tau φ
  simp only [fourPointHSLMomenta_one, fourPointHSLMomenta_two, EuclideanSpace.equiv,
    PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    E * (-E * Real.cos φ) + 0 * (-E * Real.sin φ) - E * -E = E ^ 2 * (1 - Real.cos φ) := by ring
    _ = E ^ 2 * (2 * fourPointTau φ) := by rw [hcos]
    _ = 2 * E ^ 2 * fourPointTau φ := by ring

/-- Mandelstam invariant `k_0 · k_2 = 2 E² (1 - τ)`. -/
theorem fourPointHSL_mandelstam_02 (E φ : ℝ) :
    lorentzBilinReal (EuclideanSpace ℝ (Fin 2))
      (fourPointHSLMomenta E φ 0) (fourPointHSLMomenta E φ 2) =
      2 * E ^ 2 * (1 - fourPointTau φ) := by
  rw [← minkowskiBilin_real_eq_lorentzBilinReal, minkowskiBilin_apply, Fin.sum_univ_two]
  have hcos := one_sub_cos_eq_two_tau φ
  simp only [fourPointHSLMomenta_zero, fourPointHSLMomenta_two, EuclideanSpace.equiv,
    PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    -E * (-E * Real.cos φ) + 0 * (-E * Real.sin φ) - E * -E =
        E ^ 2 * (2 - (1 - Real.cos φ)) := by ring
    _ = E ^ 2 * (2 - 2 * fourPointTau φ) := by rw [hcos]
    _ = 2 * E ^ 2 * (1 - fourPointTau φ) := by ring

/-- Mandelstam ratio `-t / s = τ = sin²(φ / 2)` for `E ≠ 0`, where
`s = -(k_0 + k_1)²` and `t = -(k_1 + k_2)²` under `lorentzBilinReal` (Eq. 3.2, line 213). -/
theorem fourPointTau_eq_neg_t_div_s {E φ : ℝ} (hE : E ≠ 0) :
    let B := lorentzBilinReal (EuclideanSpace ℝ (Fin 2))
    let k := fourPointHSLMomenta E φ
    let s := -B (k 0 + k 1) (k 0 + k 1)
    let t := -B (k 1 + k 2) (k 1 + k 2);
    -t / s = fourPointTau φ := by
  intro B k s t
  have hsymm := lorentzBilinReal_isSymm (EuclideanSpace ℝ (Fin 2))
  have hs : s = 4 * E ^ 2 := by
    dsimp only [s, B, k]
    rw [LinearMap.map_add₂, map_add, map_add,
      fourPointHSLMomenta_null E φ 0, fourPointHSLMomenta_null E φ 1,
      hsymm.eq (fourPointHSLMomenta E φ 1) (fourPointHSLMomenta E φ 0),
      fourPointHSL_mandelstam_01]
    ring
  have ht : t = -(4 * E ^ 2 * fourPointTau φ) := by
    dsimp only [t, B, k]
    rw [LinearMap.map_add₂, map_add, map_add,
      fourPointHSLMomenta_null E φ 1, fourPointHSLMomenta_null E φ 2,
      hsymm.eq (fourPointHSLMomenta E φ 2) (fourPointHSLMomenta E φ 1),
      fourPointHSL_mandelstam_12]
    ring
  have h4 : (4 : ℝ) ≠ 0 := by
    rw [show (4 : ℝ) = 2 * 2 by ring]
    exact mul_ne_zero two_ne_zero two_ne_zero
  have h4E : 4 * E ^ 2 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 hE)
  rw [hs, ht, neg_neg, mul_div_cancel_left₀ _ h4E]

/-- Kinematic scale `Λ = -k_0 · k_1 = 2 E²` for `4`-point HSL momenta. -/
theorem fourPointHSL_saddleLambda (E φ : ℝ) :
    saddleLambda (lorentzBilinReal (EuclideanSpace ℝ (Fin 2)))
      (fourPointHSLMomenta E φ) (by omega) = 2 * E ^ 2 := by
  rw [saddleLambda_def, Fin.mk_zero, Fin.mk_one, fourPointHSL_mandelstam_01]
  ring

/-- Gauge-fixed `4`-point vector `K_2(x_2) = x_2⁻¹ • k_0 - (1 - x_2)⁻¹ • k_2` (line 223). -/
noncomputable def fourPointK2 (E φ x₂ : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  x₂⁻¹ • fourPointHSLMomenta E φ 0 - (1 - x₂)⁻¹ • fourPointHSLMomenta E φ 2

theorem fourPointK2_def (E φ x₂ : ℝ) :
    fourPointK2 E φ x₂ =
      x₂⁻¹ • fourPointHSLMomenta E φ 0 - (1 - x₂)⁻¹ • fourPointHSLMomenta E φ 2 := by
  rw [fourPointK2]

/-- Coordinate derivative `∂_{x₂} K_2(x_2) = -(x_2²)⁻¹ • k_0 - ((1 - x_2)²)⁻¹ • k_2`. -/
noncomputable def fourPointDK2 (E φ x₂ : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  -((x₂ ^ 2)⁻¹ • fourPointHSLMomenta E φ 0) - ((1 - x₂) ^ 2)⁻¹ • fourPointHSLMomenta E φ 2

theorem fourPointDK2_def (E φ x₂ : ℝ) :
    fourPointDK2 E φ x₂ =
      -((x₂ ^ 2)⁻¹ • fourPointHSLMomenta E φ 0) -
        ((1 - x₂) ^ 2)⁻¹ • fourPointHSLMomenta E φ 2 := by
  rw [fourPointDK2]

/-- Agreement of `fourPointK2 E φ x₂` with the gauge-fixed sum from
`hasDerivAt_saddlePotentialGF_coord` on `![0, x₂, 1, x₃]`. -/
theorem fourPointK2_eq_gfVec (E φ x₂ x₃ : ℝ) :
    (-∑ i ∈ Finset.Iio (⟨3, by omega⟩ : Fin 4) with i ≠ 1,
      ((![0, x₂, 1, x₃] i - ![0, x₂, 1, x₃] 1)⁻¹) • fourPointHSLMomenta E φ i) =
      fourPointK2 E φ x₂ := by
  rw [fourPointK2_def]
  have hS : (Finset.Iio (⟨3, by omega⟩ : Fin 4)).filter (· ≠ 1) = {0, 2} := by
    decide
  have h0 : (![0, x₂, 1, x₃] : Fin 4 → ℝ) 0 = 0 := rfl
  have h1 : (![0, x₂, 1, x₃] : Fin 4 → ℝ) 1 = x₂ := rfl
  have h2 : (![0, x₂, 1, x₃] : Fin 4 → ℝ) 2 = 1 := rfl
  rw [hS, Finset.sum_pair (by decide), h0, h1, h2, zero_sub, inv_neg, neg_smul]
  abel

/-- Analytic derivative of `x₂ ↦ fourPointK2 E φ x₂` away from `x₂ = 0` and `x₂ = 1`. -/
theorem hasDerivAt_fourPointK2 (E φ : ℝ) {x₂ : ℝ} (hx₀ : x₂ ≠ 0) (hx₁ : x₂ ≠ 1) :
    HasDerivAt (fourPointK2 E φ) (fourPointDK2 E φ x₂) x₂ := by
  have hfun : fourPointK2 E φ =
      fun t ↦ t⁻¹ • fourPointHSLMomenta E φ 0 - (1 - t)⁻¹ • fourPointHSLMomenta E φ 2 := by
    funext t
    rw [fourPointK2_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(x₂ ^ 2)⁻¹) x₂ := hasDerivAt_inv hx₀
  have h1x : 1 - x₂ ≠ 0 := sub_ne_zero.mpr hx₁.symm
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹) ((1 - x₂) ^ 2)⁻¹ x₂ := by
    have h2' := ((hasDerivAt_id' x₂).const_sub (1 : ℝ)).fun_inv h1x
    simpa only [neg_neg, one_div] using h2'
  have hs1 := h1.smul_const (fourPointHSLMomenta E φ 0)
  have hs2 := h2.smul_const (fourPointHSLMomenta E φ 2)
  have hsub := hs1.fun_sub hs2
  rw [show (-(x₂ ^ 2)⁻¹) • fourPointHSLMomenta E φ 0 -
      ((1 - x₂) ^ 2)⁻¹ • fourPointHSLMomenta E φ 2 = fourPointDK2 E φ x₂ by
    rw [fourPointDK2_def, neg_smul]] at hsub
  rw [hfun]
  exact hsub

/-- Derivative of the gauge-fixed `4`-point saddle-point potential at `(0, x₂, 1, x₃)`. -/
theorem hasDerivAt_fourPointSaddlePotentialGF {E φ x₂ x₃ : ℝ}
    (hx₀ : x₂ ≠ 0) (hx₁ : x₂ ≠ 1) :
    HasDerivAt
      (fun t ↦ saddlePotentialGF (lorentzBilinReal (EuclideanSpace ℝ (Fin 2)))
        (fourPointHSLMomenta E φ) (by omega) ![0, t, 1, x₃])
      (-(lorentzBilinReal (EuclideanSpace ℝ (Fin 2)) (fourPointHSLMomenta E φ 1)
        (fourPointK2 E φ x₂)) / (2 * E ^ 2)) x₂ := by
  have hx : Set.InjOn ![0, x₂, 1, x₃] {i : Fin 4 | i.val < 4 - 1} := by
    intro i hi j hj hij
    simp only [Set.mem_ofPred_eq] at hi hj
    fin_cases i <;> fin_cases j
    all_goals dsimp only at hi hj hij
    all_goals first
      | rfl
      | omega
      | exact absurd hij hx₀
      | exact absurd hij.symm hx₀
      | exact absurd hij hx₁
      | exact absurd hij.symm hx₁
      | exact absurd hij zero_ne_one
      | exact absurd hij.symm zero_ne_one
  have h := hasDerivAt_saddlePotentialGF_coord
    (lorentzBilinReal_isSymm (EuclideanSpace ℝ (Fin 2)))
    (fourPointHSLMomenta E φ) (by omega) hx (p := 1) (by decide)
  have hupd :
      (fun t ↦ saddlePotentialGF (lorentzBilinReal (EuclideanSpace ℝ (Fin 2)))
        (fourPointHSLMomenta E φ) (by omega) (Function.update ![0, x₂, 1, x₃] 1 t)) =
        fun t ↦ saddlePotentialGF (lorentzBilinReal (EuclideanSpace ℝ (Fin 2)))
          (fourPointHSLMomenta E φ) (by omega) ![0, t, 1, x₃] := by
    ext t
    congr 1
    ext i
    fin_cases i <;> simp
  rw [hupd, fourPointK2_eq_gfVec, fourPointHSL_saddleLambda] at h
  exact h

/-- Explicit `4`-point gauge-fixed saddle-point equation: `k_1 · K_2(x_2) = 0 ↔ x_2 = (1 - τ)⁻¹`
for `E ≠ 0`, `x_2 ∉ {0, 1}`, and `τ ≠ 1` (line 213). -/
theorem fourPointSaddlePoint_iff {E φ x₂ : ℝ} (hE : E ≠ 0)
    (hx₀ : x₂ ≠ 0) (hx₁ : x₂ ≠ 1) (hτ₁ : fourPointTau φ ≠ 1) :
    lorentzBilinReal (EuclideanSpace ℝ (Fin 2)) (fourPointHSLMomenta E φ 1)
        (fourPointK2 E φ x₂) = 0 ↔
      x₂ = (1 - fourPointTau φ)⁻¹ := by
  let B := lorentzBilinReal (EuclideanSpace ℝ (Fin 2))
  let k := fourPointHSLMomenta E φ
  have hsymm := lorentzBilinReal_isSymm (EuclideanSpace ℝ (Fin 2))
  have hk10 : B (k 1) (k 0) = -2 * E ^ 2 := by
    rw [hsymm.eq (k 1) (k 0)]
    exact fourPointHSL_mandelstam_01 E φ
  have hk12 : B (k 1) (k 2) = 2 * E ^ 2 * fourPointTau φ := fourPointHSL_mandelstam_12 E φ
  have hexpr : B (k 1) (fourPointK2 E φ x₂) =
      2 * E ^ 2 * ((1 - fourPointTau φ) * x₂ - 1) / (x₂ * (1 - x₂)) := by
    rw [fourPointK2_def, map_sub, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul,
      smul_eq_mul, hk10, hk12]
    have h1x : 1 - x₂ ≠ 0 := sub_ne_zero.mpr hx₁.symm
    field_simp
    ring
  have hden : x₂ * (1 - x₂) ≠ 0 := mul_ne_zero hx₀ (sub_ne_zero.mpr hx₁.symm)
  have h2E : 2 * E ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hE)
  have h1τ : 1 - fourPointTau φ ≠ 0 := sub_ne_zero.mpr hτ₁.symm
  rw [hexpr, div_eq_zero_iff, mul_eq_zero]
  simp only [h2E, hden, false_or, or_false, sub_eq_zero]
  constructor
  · intro h
    exact eq_inv_of_mul_eq_one_right (by linarith)
  · intro h
    rw [h, mul_inv_cancel₀ h1τ]

/-- Critical point characterization of the gauge-fixed `4`-point saddle-point potential
(line 213). -/
theorem fourPointSaddlePotentialGF_deriv_eq_zero_iff {E φ x₂ x₃ : ℝ} (hE : E ≠ 0)
    (hx₀ : x₂ ≠ 0) (hx₁ : x₂ ≠ 1) (hτ₁ : fourPointTau φ ≠ 1) :
    deriv (fun t ↦ saddlePotentialGF (lorentzBilinReal (EuclideanSpace ℝ (Fin 2)))
      (fourPointHSLMomenta E φ) (by omega) ![0, t, 1, x₃]) x₂ = 0 ↔
      x₂ = (1 - fourPointTau φ)⁻¹ := by
  have h2E : 2 * E ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hE)
  rw [(hasDerivAt_fourPointSaddlePotentialGF hx₀ hx₁).deriv, div_eq_zero_iff, neg_eq_zero]
  simp only [h2E, or_false]
  exact fourPointSaddlePoint_iff hE hx₀ hx₁ hτ₁

/-- Non-degenerate scattering angle (`sin φ ≠ 0`) ensures `τ ≠ 0` and `τ ≠ 1`. -/
theorem fourPointTau_ne_zero_and_ne_one {φ : ℝ} (hφ : Real.sin φ ≠ 0) :
    fourPointTau φ ≠ 0 ∧ fourPointTau φ ≠ 1 := by
  have h2 : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    have := Real.sin_two_mul (φ / 2)
    rwa [show 2 * (φ / 2) = φ by ring] at this
  rw [h2] at hφ
  have hsin : Real.sin (φ / 2) ≠ 0 := fun h ↦ hφ (by simp [h])
  have hcos : Real.cos (φ / 2) ≠ 0 := fun h ↦ hφ (by simp [h])
  rw [fourPointTau_def]
  refine ⟨pow_ne_zero 2 hsin, ?_⟩
  have hsq : 1 - Real.sin (φ / 2) ^ 2 = Real.cos (φ / 2) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (φ / 2)]
  intro h1
  rw [h1, sub_self] at hsq
  exact hcos (sq_eq_zero_iff.mp hsq.symm)

/-- Explicit `4`-point `K`-identity at the gauge-fixed saddle point `x_2 = (1 - τ)⁻¹`
(Eq. `\ref{aaa}`, line 218). -/
theorem fourPoint_kIdentity {E φ : ℝ} (hτ₀ : fourPointTau φ ≠ 0) (hτ₁ : fourPointTau φ ≠ 1) :
    let x₂ := (1 - fourPointTau φ)⁻¹
    let K₂ := fourPointK2 E φ x₂
    let dK₂ := fourPointDK2 E φ x₂
    lorentzBilinReal (EuclideanSpace ℝ (Fin 2)) K₂ K₂ +
      2 * lorentzBilinReal (EuclideanSpace ℝ (Fin 2)) (fourPointHSLMomenta E φ 1) dK₂ = 0 := by
  intro x₂ K₂ dK₂
  let B := lorentzBilinReal (EuclideanSpace ℝ (Fin 2))
  let k := fourPointHSLMomenta E φ
  have hsymm := lorentzBilinReal_isSymm (EuclideanSpace ℝ (Fin 2))
  have hk00 : B (k 0) (k 0) = 0 := fourPointHSLMomenta_null E φ 0
  have hk22 : B (k 2) (k 2) = 0 := fourPointHSLMomenta_null E φ 2
  have hk02 : B (k 0) (k 2) = 2 * E ^ 2 * (1 - fourPointTau φ) :=
    fourPointHSL_mandelstam_02 E φ
  have hk10 : B (k 1) (k 0) = -2 * E ^ 2 := by
    rw [hsymm.eq (k 1) (k 0)]
    exact fourPointHSL_mandelstam_01 E φ
  have hk12 : B (k 1) (k 2) = 2 * E ^ 2 * fourPointTau φ := fourPointHSL_mandelstam_12 E φ
  have h1τ : 1 - fourPointTau φ ≠ 0 := sub_ne_zero.mpr hτ₁.symm
  have hx₂ : x₂ ≠ 0 := inv_ne_zero h1τ
  have h1x₂_eq : 1 - x₂ = -fourPointTau φ / (1 - fourPointTau φ) := by
    dsimp only [x₂]
    field_simp
    ring
  have h1x₂ : 1 - x₂ ≠ 0 := by
    rw [h1x₂_eq]
    exact div_ne_zero (neg_ne_zero.mpr hτ₀) h1τ
  have hKK : B K₂ K₂ = -(2 * B (k 0) (k 2)) / (x₂ * (1 - x₂)) := by
    dsimp only [K₂, B, k]
    rw [fourPointK2_def, map_sub, LinearMap.map_sub₂, LinearMap.map_sub₂]
    simp only [LinearMap.smul_apply, LinearMap.map_smul, smul_eq_mul]
    rw [hk00, hk22, hsymm.eq (fourPointHSLMomenta E φ 2) (fourPointHSLMomenta E φ 0)]
    field_simp
    ring
  have hkdK : 2 * B (k 1) dK₂ =
      -(2 * B (k 1) (k 0)) / x₂ ^ 2 - (2 * B (k 1) (k 2)) / (1 - x₂) ^ 2 := by
    dsimp only [dK₂, B]
    rw [fourPointDK2_def, map_sub, map_neg, LinearMap.map_smul, LinearMap.map_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [hKK, hkdK, hk02, hk10, hk12, h1x₂_eq]
  dsimp only [x₂]
  field_simp
  ring

/-- At any critical point `x_2 ∉ {0, 1}` of the gauge-fixed `4`-point saddle-point potential
with `E ≠ 0` and `sin φ ≠ 0`, `x_2 = (1 - τ)⁻¹` and the `4`-point `K`-identity (Eq. `\ref{aaa}`)
holds. -/
theorem fourPointSaddlePotentialGF_crit_and_kIdentity {E φ x₂ x₃ : ℝ} (hE : E ≠ 0)
    (hφ : Real.sin φ ≠ 0) (hx₀ : x₂ ≠ 0) (hx₁ : x₂ ≠ 1)
    (hcrit : deriv (fun t ↦ saddlePotentialGF (lorentzBilinReal (EuclideanSpace ℝ (Fin 2)))
      (fourPointHSLMomenta E φ) (by omega) ![0, t, 1, x₃]) x₂ = 0) :
    x₂ = (1 - fourPointTau φ)⁻¹ ∧
      lorentzBilinReal (EuclideanSpace ℝ (Fin 2))
          (fourPointK2 E φ x₂) (fourPointK2 E φ x₂) +
        2 * lorentzBilinReal (EuclideanSpace ℝ (Fin 2))
          (fourPointHSLMomenta E φ 1) (fourPointDK2 E φ x₂) = 0 := by
  have ⟨hτ₀, hτ₁⟩ := fourPointTau_ne_zero_and_ne_one hφ
  have hx₂ : x₂ = (1 - fourPointTau φ)⁻¹ :=
    (fourPointSaddlePotentialGF_deriv_eq_zero_iff hE hx₀ hx₁ hτ₁).mp hcrit
  refine ⟨hx₂, ?_⟩
  rw [hx₂]
  exact fourPoint_kIdentity hτ₀ hτ₁

end FourPointHSL

end Papers.arxiv_2608_28311
