module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Alhejji, Cole Kelson-Packer, "A
   majorization relation for a sum of two tensor products of positive semidefinite operators",
   arXiv:2607.07913, https://arxiv.org/abs/2607.07913. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.UpperLower.Basic
public import Papers.arxiv_2607_07913.TensorHilbert
import Papers.arxiv_2607_07913.FlagPosetIntersection
import Papers.arxiv_2607_07913.LinearProgramReduction

/-!
# Projector Majorization and the Main Tensor-Product Majorization Theorem

This module completes the proof of the main theorem of Alhejji–Kelson-Packer (`arXiv:2607.07913`)
under standard Lean axioms:

1. **Eigenvalue profile and orthogonal-constraint projector majorization**:
   defines `twoOneZeroProfile N m₂ m₁` representing the sorted vector
   $(2, \ldots, 2, 1, \ldots, 1, 0, \ldots, 0) \in \mathbb{R}^N$, establishes its prefix sums and
   majorization monotonicity, and proves that for finite-dimensional subspaces $U, W$ with
   $U_1 \subseteq U$, $W_1 \subseteq W$, $U_1 \perp W$, and $W_1 \perp U$,
   $\lambda(P_U + P_W) \preceq (2, \ldots, 2, 1, \ldots, 1, 0, \ldots, 0)$ with
   $m_2 = \min(\dim U - \dim U_1, \dim W - \dim W_1)$ twos and
   $m_1 = \dim U + \dim W - 2 m_2$ ones.
2. **Majorization for sums of downward-closed product-basis projectors**:
   combines the flag-poset intersection dimension bound (`finrank_span_lower_inf_span_upper_ge`)
   with `two_proj_majorizedBy_of_orth_subspaces` to prove
   $\lambda(\sum_{x \in \Omega^{(A)}} \ket{\mathbf{a}_x}\bra{\mathbf{a}_x} +
     \sum_{x \in \Omega^{(B)}} \ket{\mathbf{b}_x}\bra{\mathbf{b}_x}) \preceq
   \lambda(\sum_{x \in \Omega^{(A)}} \ket{\mathbf{e}_x}\bra{\mathbf{e}_x} +
     \sum_{x \in \Omega^{(B)}} \ket{\mathbf{e}_x}\bra{\mathbf{e}_x})$.
3. **Main theorem**: combines `theorem_majorization_for_proj_sum` with the linear-programming
   reduction from `LinearProgramReduction.lean` to prove
   $\lambda(\bigotimes_{i=1}^n A_i + \bigotimes_{i=1}^n B_i) \preceq
     \bigotimes_{i=1}^n \lambda(A_i) + \bigotimes_{i=1}^n \lambda(B_i)$
   both over any `[RCLike 𝕜]` and specifically over `ℂ`, together with a concrete non-commuting
   two-qubit non-vacuity witness.

## Main declarations

* `Papers.«arxiv-2607.07913».twoOneZeroProfile`: the `(2, ..., 2, 1, ..., 1, 0, ..., 0)` profile.
* `Papers.«arxiv-2607.07913».two_proj_majorizedBy_of_orth_subspaces`: majorization bound for the
  sum of two orthogonal projections with orthogonal components.
* `Papers.«arxiv-2607.07913».theorem_majorization_for_proj_sum`: majorization for sums of two
  downward-closed product-basis projectors.
* `Papers.«arxiv-2607.07913».theorem_main_tensor_psd_majorization_sortedOp`,
  `Papers.«arxiv-2607.07913».theorem_main_tensor_psd_majorization`,
  `Papers.«arxiv-2607.07913».theorem_main_tensor_psd_majorization_complex`: the main
  tensor-product eigenvalue majorization theorem.
* `Papers.«arxiv-2607.07913».nonvacuity_main_theorem_qubit_pair`: non-vacuity witness on
  non-commuting positive semidefinite operators on $\mathbb{C}^2 \otimes \mathbb{C}^2$.

## Source correspondence

* `\label{thm: main theorem}` (`main.tex`, lines 74–81):
  `theorem_main_tensor_psd_majorization`, `theorem_main_tensor_psd_majorization_complex`.
* `\label{thm: majorization for proj sum}` (`main.tex`, lines
  99–105, proof lines 335–339): `theorem_majorization_for_proj_sum`.
* `\label{lem: two proj maj rel with orth const}` (`main.tex`,
  lines 311–330): `two_proj_majorizedBy_of_orth_subspaces`.
-/

public section

namespace Papers.arxiv_2607_07913

open scoped TensorHilbert PiTensorProduct InnerProductSpace BigOperators TensorProduct

/-! ### 1. The `(2, ..., 2, 1, ..., 1, 0, ..., 0)` Profile and Orthogonal Projections -/

section TwoOneZeroProfile

/-- The sorted profile vector `(2, ..., 2, 1, ..., 1, 0, ..., 0)` of length `N` having `m₂`
entries equal to `2`, `m₁` entries equal to `1`, and the remaining entries equal to `0`. -/
def twoOneZeroProfile (N m₂ m₁ : ℕ) : Fin N → ℝ :=
  fun i ↦ if i.val < m₂ then 2 else if i.val < m₂ + m₁ then 1 else 0

/-- Unapplied defining equation for `twoOneZeroProfile`. -/
theorem twoOneZeroProfile_def (N m₂ m₁ : ℕ) :
    twoOneZeroProfile N m₂ m₁ =
      fun i ↦ if i.val < m₂ then 2 else if i.val < m₂ + m₁ then 1 else 0 := by
  rfl

/-- Coordinate evaluation of `twoOneZeroProfile`. -/
@[simp]
theorem twoOneZeroProfile_apply (N m₂ m₁ : ℕ) (i : Fin N) :
    twoOneZeroProfile N m₂ m₁ i =
      if i.val < m₂ then 2 else if i.val < m₂ + m₁ then 1 else 0 := by
  rfl

/-- `twoOneZeroProfile N m₂ m₁` is antitone. -/
theorem twoOneZeroProfile_antitone (N m₂ m₁ : ℕ) :
    Antitone (twoOneZeroProfile N m₂ m₁) := by
  intro i j hij
  simp only [twoOneZeroProfile_apply]
  have hij' : i.val ≤ j.val := hij
  split_ifs <;> first | omega | norm_num

private lemma card_fin_filter_lt {N r : ℕ} (hr : r ≤ N) :
    (Finset.univ.filter (fun i : Fin N ↦ i.val < r)).card = r := by
  have hbij :
      (Finset.univ.filter (fun i : Fin N ↦ i.val < r)).card = (Finset.univ : Finset (Fin r)).card :=
    Finset.card_bij (fun (i : Fin N) hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
      (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hr⟩, by simp, Fin.ext rfl⟩)
  simpa using hbij

private lemma sum_indicator_lt_filter {N a k : ℕ} (hk : k ≤ N) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k),
        (if i.val < a then (1 : ℝ) else 0) = (min k a : ℕ) := by
  rw [Finset.sum_boole]
  have hfilt :
      (Finset.univ.filter (fun i : Fin N ↦ i.val < k)).filter (fun i : Fin N ↦ i.val < a) =
        Finset.univ.filter (fun i : Fin N ↦ i.val < min k a) := by
    ext i
    simp [lt_min_iff]
  rw [hfilt, card_fin_filter_lt (le_trans (Nat.min_le_left k a) hk)]

/-- Exact prefix sums of `twoOneZeroProfile N m₂ m₁` for all `k ≤ N`. -/
theorem prefixSum_twoOneZeroProfile (N m₂ m₁ : ℕ) {k : ℕ} (hk : k ≤ N) :
    TauCeti.prefixSum k (twoOneZeroProfile N m₂ m₁) =
      (min k m₂ + min k (m₂ + m₁) : ℕ) := by
  rw [TauCeti.prefixSum_def]
  have hsplit : ∀ i : Fin N,
      twoOneZeroProfile N m₂ m₁ i =
        (if i.val < m₂ then (1 : ℝ) else 0) + (if i.val < m₂ + m₁ then (1 : ℝ) else 0) := by
    intro i
    simp only [twoOneZeroProfile_apply]
    split_ifs <;> first | omega | norm_num
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, sum_indicator_lt_filter hk, sum_indicator_lt_filter hk, Nat.cast_add]

/-- Total sum of `twoOneZeroProfile N m₂ m₁` equals `2 * m₂ + m₁` when `m₂ + m₁ ≤ N`. -/
theorem sum_twoOneZeroProfile {N m₂ m₁ : ℕ} (hm : m₂ + m₁ ≤ N) :
    ∑ i : Fin N, twoOneZeroProfile N m₂ m₁ i = (2 * m₂ + m₁ : ℕ) := by
  have hN : TauCeti.prefixSum N (twoOneZeroProfile N m₂ m₁) =
      ∑ i : Fin N, twoOneZeroProfile N m₂ m₁ i := by
    rw [TauCeti.prefixSum_def]
    congr 1
    ext i
    simp
  rw [← hN, prefixSum_twoOneZeroProfile N m₂ m₁ le_rfl,
    Nat.min_eq_right (le_trans (Nat.le_add_right m₂ m₁) hm), Nat.min_eq_right hm]
  norm_cast
  omega

/-- Monotonicity of `twoOneZeroProfile` in the majorization order: for fixed total sum
`2 * m₂ + m₁ = 2 * m₂' + m₁'`, increasing the multiplicity of `2` moves up in majorization. -/
theorem majorizedBy_twoOneZeroProfile_of_le {N m₂ m₁ m₂' m₁' : ℕ}
    (hm : m₂ + m₁ ≤ N) (hm' : m₂' + m₁' ≤ N)
    (hle : m₂ ≤ m₂') (hsum : 2 * m₂ + m₁ = 2 * m₂' + m₁') :
    TauCeti.MajorizedBy (twoOneZeroProfile N m₂ m₁) (twoOneZeroProfile N m₂' m₁') := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_def,
    TauCeti.decSort_eq_self_of_antitone (twoOneZeroProfile_antitone N m₂ m₁),
    TauCeti.decSort_eq_self_of_antitone (twoOneZeroProfile_antitone N m₂' m₁'),
    sum_twoOneZeroProfile hm, sum_twoOneZeroProfile hm', hsum]
  refine ⟨fun k ↦ ?_, rfl⟩
  rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k,
    prefixSum_twoOneZeroProfile N m₂ m₁ (Nat.min_le_right k N),
    prefixSum_twoOneZeroProfile N m₂' m₁' (Nat.min_le_right k N)]
  norm_cast
  omega

private lemma antitone_eq_twoOneZeroProfile {N : ℕ} {y : Fin N → ℝ} (hy : Antitone y)
    (hvals : ∀ i, y i = 2 ∨ y i = 1 ∨ y i = 0) :
    y = twoOneZeroProfile N
      (Finset.univ.filter fun i : Fin N ↦ y i = 2).card
      (Finset.univ.filter fun i : Fin N ↦ y i = 1).card := by
  set m₂ := (Finset.univ.filter fun i : Fin N ↦ y i = 2).card
  set m₁ := (Finset.univ.filter fun i : Fin N ↦ y i = 1).card
  have hlt_iff : ∀ (c : ℝ) (hc : ∀ i, c ≤ y i ∨ y i < c) (i : Fin N),
      c ≤ y i ↔ i.val < (Finset.univ.filter fun j : Fin N ↦ c ≤ y j).card := by
    intro c _ i
    constructor
    · intro hi
      have hsub : Finset.univ.filter (fun j : Fin N ↦ j.val < i.val + 1) ⊆
          Finset.univ.filter (fun j : Fin N ↦ c ≤ y j) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact le_trans hi (hy (show j ≤ i from Nat.lt_succ_iff.mp hj))
      have hcard := Finset.card_le_card hsub
      rw [card_fin_filter_lt i.isLt] at hcard
      exact Nat.succ_le_iff.mp hcard
    · intro hi
      by_contra hne
      have hsub : Finset.univ.filter (fun j : Fin N ↦ c ≤ y j) ⊆
          Finset.univ.filter (fun j : Fin N ↦ j.val < i.val) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hge
        have hle : y j ≤ y i := hy (Nat.le_of_not_lt hge)
        linarith
      have hcard := Finset.card_le_card hsub
      rw [card_fin_filter_lt (le_of_lt i.isLt)] at hcard
      omega
  have hge2_eq : (Finset.univ.filter fun j : Fin N ↦ (2 : ℝ) ≤ y j) =
      Finset.univ.filter fun j : Fin N ↦ y j = 2 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hvals j with h | h | h <;> constructor <;> intro hc <;> linarith
  have hge1_card : (Finset.univ.filter fun j : Fin N ↦ (1 : ℝ) ≤ y j).card = m₂ + m₁ := by
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin N ↦ y j = 2)
        (Finset.univ.filter fun j : Fin N ↦ y j = 1) := by
      refine Finset.disjoint_left.mpr fun j h2 h1 ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2 h1
      linarith
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    rcases hvals j with h | h | h
    · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ by linarith⟩
    · exact ⟨fun _ ↦ Or.inr h, fun _ ↦ by linarith⟩
    · exact ⟨fun hc ↦ by linarith, fun hc ↦ by rcases hc with hc | hc <;> linarith⟩
  have hlt2 : ∀ i : Fin N, (2 : ℝ) ≤ y i ↔ i.val < m₂ := by
    intro i
    simpa only [hge2_eq] using hlt_iff 2 (fun j ↦ le_or_gt 2 (y j)) i
  have hlt1 : ∀ i : Fin N, (1 : ℝ) ≤ y i ↔ i.val < m₂ + m₁ := by
    intro i
    simpa only [hge1_card] using hlt_iff 1 (fun j ↦ le_or_gt 1 (y j)) i
  funext i
  simp only [twoOneZeroProfile_apply]
  by_cases h2 : i.val < m₂
  · have hge : 2 ≤ y i := (hlt2 i).mpr h2
    have hy2 : y i = 2 := by rcases hvals i with h | h | h <;> linarith
    simp [h2, hy2]
  · by_cases h1 : i.val < m₂ + m₁
    · have hnot2 : ¬ (2 ≤ y i) := mt (hlt2 i).mp h2
      have hge1 : 1 ≤ y i := (hlt1 i).mpr h1
      have hy1 : y i = 1 := by rcases hvals i with h | h | h <;> linarith
      simp [h2, h1, hy1]
    · have hnot1 : ¬ (1 ≤ y i) := mt (hlt1 i).mp h1
      have hy0 : y i = 0 := by rcases hvals i with h | h | h <;> linarith
      simp [h2, h1, hy0]

end TwoOneZeroProfile

section OrthogonalProjectionMajorization

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

omit [FiniteDimensional 𝕜 E] in
private lemma le_orthogonal_comm {A B : Submodule 𝕜 E} (h : A ≤ Bᗮ) : B ≤ Aᗮ := by
  intro b hb
  rw [Submodule.mem_orthogonal]
  intro a ha
  exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal B a).mp (h ha) b hb)

omit [FiniteDimensional 𝕜 E] in
private lemma le_orthogonal_sup {A B C : Submodule 𝕜 E} (hAB : A ≤ Bᗮ) (hAC : A ≤ Cᗮ) :
    A ≤ (B ⊔ C)ᗮ := by
  intro a ha
  rw [Submodule.mem_orthogonal]
  intro x hx
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
  rw [inner_add_left, (Submodule.mem_orthogonal B a).mp (hAB ha) b hb,
    (Submodule.mem_orthogonal C a).mp (hAC ha) c hc, add_zero]

omit [FiniteDimensional 𝕜 E] in
private lemma inf_eq_bot_of_le_orthogonal {A B : Submodule 𝕜 E} (h : A ≤ Bᗮ) : A ⊓ B = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hxA, hxB⟩
  rw [Submodule.mem_bot]
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal B x).mp (h hxA) x hxB)

private lemma starProjection_apply_eq_zero_of_mem_orthogonal {U : Submodule 𝕜 E} {x : E}
    (hx : x ∈ Uᗮ) : U.starProjection x = 0 := by
  rw [Submodule.starProjection_apply,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hx]
  rfl

private lemma starProjection_eq_of_eq {A B : Submodule 𝕜 E} (h : A = B) :
    A.starProjection.toLinearMap = B.starProjection.toLinearMap := by
  subst h
  rfl

private lemma eigenvalues_congr {S T : E →ₗ[𝕜] E} (hST : S = T)
    (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    {N : ℕ} (hN : Module.finrank 𝕜 E = N) :
    hS.eigenvalues hN = hT.eigenvalues hN := by
  subst hST
  rfl

private lemma finrank_sup_of_le_orthogonal {A B : Submodule 𝕜 E} (h : A ≤ Bᗮ) :
    Module.finrank 𝕜 (A ⊔ B : Submodule 𝕜 E) = Module.finrank 𝕜 A + Module.finrank 𝕜 B := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [inf_eq_bot_of_le_orthogonal h, finrank_bot, add_zero] at hsum
  exact hsum

private lemma sup_inf_orthogonal_eq {U U₁ : Submodule 𝕜 E} (hU₁ : U₁ ≤ U) :
    (U ⊓ U₁ᗮ) ⊔ U₁ = U := by
  refine le_antisymm (sup_le inf_le_left hU₁) ?_
  intro u hu
  have hdecomp : u = U₁ᗮ.starProjection u + U₁.starProjection u := by
    rw [Submodule.starProjection_orthogonal_val, sub_add_cancel]
  rw [hdecomp]
  refine Submodule.add_mem_sup ?_ (Submodule.starProjection_apply_mem U₁ u)
  refine ⟨?_, Submodule.starProjection_apply_mem U₁ᗮ u⟩
  rw [Submodule.starProjection_orthogonal_val]
  exact U.sub_mem hu (hU₁ (Submodule.starProjection_apply_mem U₁ u))

private lemma starProjection_sup_of_le_orthogonal {A B : Submodule 𝕜 E} (hAB : A ≤ Bᗮ) :
    (A ⊔ B).starProjection.toLinearMap =
      A.starProjection.toLinearMap + B.starProjection.toLinearMap := by
  have hBA : B ≤ Aᗮ := le_orthogonal_comm hAB
  ext x
  simp only [LinearMap.add_apply, ContinuousLinearMap.coe_coe]
  have hx : x = (A ⊔ B).starProjection x + (A ⊔ B)ᗮ.starProjection x :=
    (Submodule.starProjection_add_starProjection_orthogonal x).symm
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Submodule.mem_sup.mp (Submodule.starProjection_apply_mem (A ⊔ B) x)
  set y := (A ⊔ B)ᗮ.starProjection x
  have hy : y ∈ (A ⊔ B)ᗮ := Submodule.starProjection_apply_mem (A ⊔ B)ᗮ x
  have hxa : A.starProjection x = a := by
    rw [hx, ← hab, map_add, map_add,
      Submodule.starProjection_eq_self_iff.mpr ha,
      starProjection_apply_eq_zero_of_mem_orthogonal (hBA hb),
      starProjection_apply_eq_zero_of_mem_orthogonal (Submodule.orthogonal_le le_sup_left hy),
      add_zero, add_zero]
  have hxb : B.starProjection x = b := by
    rw [hx, ← hab, map_add, map_add,
      starProjection_apply_eq_zero_of_mem_orthogonal (hAB ha),
      Submodule.starProjection_eq_self_iff.mpr hb,
      starProjection_apply_eq_zero_of_mem_orthogonal (Submodule.orthogonal_le le_sup_right hy),
      zero_add, add_zero]
  rw [hxa, hxb, hab]

private noncomputable def adaptedBasis (U : Submodule 𝕜 E) :
    OrthonormalBasis (Fin (Module.finrank 𝕜 U) ⊕ Fin (Module.finrank 𝕜 Uᗮ)) 𝕜 E := by
  let bU := stdOrthonormalBasis 𝕜 U
  let bO := stdOrthonormalBasis 𝕜 Uᗮ
  let v : Fin (Module.finrank 𝕜 U) ⊕ Fin (Module.finrank 𝕜 Uᗮ) → E :=
    Sum.elim (fun i ↦ (bU i : E)) (fun j ↦ (bO j : E))
  have hv : Orthonormal 𝕜 v := by
    refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · cases x with
      | inl i =>
        simp only [v, Sum.elim_inl]
        exact bU.orthonormal.1 i
      | inr j =>
        simp only [v, Sum.elim_inr]
        exact bO.orthonormal.1 j
    · cases x with
      | inl i =>
        cases y with
        | inl i' => simpa [v] using bU.orthonormal.2 (fun h ↦ hxy (congrArg Sum.inl h))
        | inr j => exact (Submodule.mem_orthogonal U (bO j : E)).mp (bO j).2 (bU i : E) (bU i).2
      | inr j =>
        cases y with
        | inl i =>
          exact inner_eq_zero_symm.mp
            ((Submodule.mem_orthogonal U (bO j : E)).mp (bO j).2 (bU i : E) (bU i).2)
        | inr j' => simpa [v] using bO.orthonormal.2 (fun h ↦ hxy (congrArg Sum.inr h))
  have hspan : ⊤ ≤ Submodule.span 𝕜 (Set.range v) := by
    have hcard :
        Fintype.card (Fin (Module.finrank 𝕜 U) ⊕ Fin (Module.finrank 𝕜 Uᗮ)) =
          Module.finrank 𝕜 E := by
      simp [Submodule.finrank_add_finrank_orthogonal U]
    have htop : Submodule.span 𝕜 (Set.range v) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hv.linearIndependent).trans hcard)
    exact htop.symm.le
  exact (Module.Basis.mk hv.linearIndependent hspan).toOrthonormalBasis
    (by simpa [Module.Basis.coe_mk] using hv)

private lemma starProjection_adaptedBasis (U : Submodule 𝕜 E)
    (x : Fin (Module.finrank 𝕜 U) ⊕ Fin (Module.finrank 𝕜 Uᗮ)) :
    U.starProjection.toLinearMap (adaptedBasis U x) =
      ((Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) x : ℝ) : 𝕜) • adaptedBasis U x := by
  cases x with
  | inl i =>
    simp only [Sum.elim_inl, ContinuousLinearMap.coe_coe, RCLike.ofReal_one, one_smul]
    have hmem : adaptedBasis U (Sum.inl i) ∈ U := by
      simp only [adaptedBasis, Module.Basis.coe_toOrthonormalBasis, Module.Basis.mk_apply,
        Sum.elim_inl]
      exact (stdOrthonormalBasis 𝕜 U i).2
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  | inr j =>
    simp only [Sum.elim_inr, ContinuousLinearMap.coe_coe, RCLike.ofReal_zero, zero_smul]
    have hmem : adaptedBasis U (Sum.inr j) ∈ Uᗮ := by
      simp only [adaptedBasis, Module.Basis.coe_toOrthonormalBasis, Module.Basis.mk_apply,
        Sum.elim_inr]
      exact (stdOrthonormalBasis 𝕜 Uᗮ j).2
    exact starProjection_apply_eq_zero_of_mem_orthogonal hmem

private lemma re_trace_starProjection (U : Submodule 𝕜 E) :
    RCLike.re (LinearMap.trace 𝕜 E U.starProjection.toLinearMap) = (Module.finrank 𝕜 U : ℝ) := by
  let b := adaptedBasis U
  rw [LinearMap.trace_eq_sum_inner U.starProjection.toLinearMap b, Fintype.sum_sum_type, map_add]
  have h1 :
      RCLike.re (∑ i : Fin (Module.finrank 𝕜 U),
        ⟪b (Sum.inl i), U.starProjection.toLinearMap (b (Sum.inl i))⟫_𝕜) =
      (Module.finrank 𝕜 U : ℝ) := by
    rw [map_sum]
    have hterm : ∀ i : Fin (Module.finrank 𝕜 U),
        RCLike.re ⟪b (Sum.inl i), U.starProjection.toLinearMap (b (Sum.inl i))⟫_𝕜 = 1 := by
      intro i
      rw [starProjection_adaptedBasis U (Sum.inl i), Sum.elim_inl, inner_smul_right,
        inner_self_eq_norm_sq_to_K, b.orthonormal.1 (Sum.inl i)]
      simp
    simp_rw [hterm]
    simp
  have h2 :
      RCLike.re (∑ j : Fin (Module.finrank 𝕜 Uᗮ),
        ⟪b (Sum.inr j), U.starProjection.toLinearMap (b (Sum.inr j))⟫_𝕜) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [starProjection_adaptedBasis U (Sum.inr j), Sum.elim_inr]
    simp
  change RCLike.re (∑ i : Fin (Module.finrank 𝕜 U),
      ⟪b (Sum.inl i), U.starProjection.toLinearMap (b (Sum.inl i))⟫_𝕜) +
    RCLike.re (∑ j : Fin (Module.finrank 𝕜 Uᗮ),
      ⟪b (Sum.inr j), U.starProjection.toLinearMap (b (Sum.inr j))⟫_𝕜) = _
  rw [h1, h2, add_zero]

private lemma eigenvalues_starProjection (U : Submodule 𝕜 E) {N : ℕ}
    (hN : Module.finrank 𝕜 E = N) :
    U.starProjection_isSymmetric.eigenvalues hN =
      twoOneZeroProfile N 0 (Module.finrank 𝕜 U) := by
  let c : Fin (Module.finrank 𝕜 U) ⊕ Fin (Module.finrank 𝕜 Uᗮ) → ℝ :=
    Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  have hsum : Fintype.card (Fin (Module.finrank 𝕜 U) ⊕ Fin (Module.finrank 𝕜 Uᗮ)) = N := by
    simp [Submodule.finrank_add_finrank_orthogonal U, hN]
  let e : Fin N ≃ Fin (Module.finrank 𝕜 U) ⊕ Fin (Module.finrank 𝕜 Uᗮ) :=
    (Fintype.equivFinOfCardEq hsum).symm
  rw [eigenvalues_eq_decSort_of_diag U.starProjection_isSymmetric hN (adaptedBasis U) c
    (starProjection_adaptedBasis U) e]
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (c ∘ e)
  have hvals : ∀ i : Fin N, TauCeti.decSort (c ∘ e) i = 2 ∨ TauCeti.decSort (c ∘ e) i = 1 ∨
      TauCeti.decSort (c ∘ e) i = 0 := by
    intro i
    rw [congrFun hσ i, Function.comp_apply, Function.comp_apply]
    cases e (σ i) <;> simp [c]
  rw [antitone_eq_twoOneZeroProfile (TauCeti.decSort_antitone (c ∘ e)) hvals]
  congr 1
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    rw [congrFun hσ i, Function.comp_apply, Function.comp_apply]
    cases e (σ i) <;> simp [c]
  · have hbij :
        (Finset.univ : Finset (Fin (Module.finrank 𝕜 U))).card =
          (Finset.univ.filter fun i : Fin N ↦ TauCeti.decSort (c ∘ e) i = 1).card :=
      Finset.card_bij (fun r _ ↦ σ.symm (e.symm (Sum.inl r)))
        (fun r _ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [congrFun hσ, Function.comp_apply, Function.comp_apply,
            Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          simp [c])
        (fun _ _ _ _ h ↦ Sum.inl.inj (e.symm.injective (σ.symm.injective h)))
        (fun i hi ↦ by
          have hval := (Finset.mem_filter.mp hi).2
          rw [congrFun hσ i, Function.comp_apply, Function.comp_apply] at hval
          cases h : e (σ i) with
          | inl r =>
            refine ⟨r, Finset.mem_univ _, ?_⟩
            rw [← h, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          | inr j =>
            rw [h] at hval
            simp [c] at hval)
    simpa using hbij.symm

private lemma topEigSum_starProjection (U : Submodule 𝕜 E) {N : ℕ}
    (hN : Module.finrank 𝕜 E = N) {k : ℕ} (hk : k ≤ N) :
    topEigSum U.starProjection_isSymmetric hN k = (min k (Module.finrank 𝕜 U) : ℕ) := by
  rw [topEigSum_def, eigenvalues_starProjection U hN,
    prefixSum_twoOneZeroProfile N 0 (Module.finrank 𝕜 U) hk]
  simp

private lemma topEigSum_starProjection_add_le (A B : Submodule 𝕜 E) {N : ℕ}
    (hN : Module.finrank 𝕜 E = N) {k : ℕ} (hk : k ≤ N) :
    topEigSum (A.starProjection_isSymmetric.add B.starProjection_isSymmetric) hN k ≤
      (min k (Module.finrank 𝕜 A) + min k (Module.finrank 𝕜 B) : ℕ) := by
  let hAB := A.starProjection_isSymmetric.add B.starProjection_isSymmetric
  let w : Fin k → E := fun r ↦ hAB.eigenvectorBasis hN ⟨r.val, lt_of_lt_of_le r.isLt hk⟩
  have hw : Orthonormal 𝕜 w :=
    (hAB.eigenvectorBasis hN).orthonormal.comp _ fun _ _ h ↦
      Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
  rw [← sum_re_inner_eigenvectorBasis_eq_topEigSum hAB hN hk]
  have hsplit :
      (∑ r : Fin k, RCLike.re ⟪(A.starProjection.toLinearMap + B.starProjection.toLinearMap) (w r),
        w r⟫_𝕜) =
      (∑ r : Fin k, RCLike.re ⟪A.starProjection.toLinearMap (w r), w r⟫_𝕜) +
        (∑ r : Fin k, RCLike.re ⟪B.starProjection.toLinearMap (w r), w r⟫_𝕜) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [LinearMap.add_apply, inner_add_left, map_add]
  change (∑ r : Fin k, RCLike.re
    ⟪(A.starProjection.toLinearMap + B.starProjection.toLinearMap) (w r), w r⟫_𝕜) ≤ _
  rw [hsplit, Nat.cast_add]
  have hA := sum_re_inner_le_topEigSum A.starProjection_isSymmetric hN hw
  have hB := sum_re_inner_le_topEigSum B.starProjection_isSymmetric hN hw
  simp only [Fintype.card_fin] at hA hB
  rw [topEigSum_starProjection A hN hk] at hA
  rw [topEigSum_starProjection B hN hk] at hB
  exact add_le_add hA hB

private lemma finrank_orth_profile_le {N : ℕ} (hN : Module.finrank 𝕜 E = N)
    (U W U₁ W₁ : Submodule 𝕜 E)
    (hU₁ : U₁ ≤ U) (hW₁ : W₁ ≤ W) (hU₁W : U₁ ≤ Wᗮ) (hW₁U : W₁ ≤ Uᗮ) :
    let m₂ := min (Module.finrank 𝕜 U - Module.finrank 𝕜 U₁)
      (Module.finrank 𝕜 W - Module.finrank 𝕜 W₁)
    let m₁ := Module.finrank 𝕜 U + Module.finrank 𝕜 W - 2 * m₂
    m₂ + m₁ ≤ N := by
  intro m₂ m₁
  let U' : Submodule 𝕜 E := U ⊓ U₁ᗮ
  let W' : Submodule 𝕜 E := W ⊓ W₁ᗮ
  have hU₁W₁ : U₁ ≤ W₁ᗮ := le_trans hU₁W (Submodule.orthogonal_le hW₁)
  have hU'orth : U' ≤ (U₁ ⊔ W₁)ᗮ :=
    le_orthogonal_sup inf_le_right (le_trans inf_le_left (le_orthogonal_comm hW₁U))
  have hW'orth : W' ≤ (U₁ ⊔ W₁)ᗮ :=
    le_orthogonal_sup (le_trans inf_le_left (le_orthogonal_comm hU₁W)) inf_le_right
  have hdimU : Module.finrank 𝕜 U = Module.finrank 𝕜 U' + Module.finrank 𝕜 U₁ := by
    rw [← sup_inf_orthogonal_eq hU₁, finrank_sup_of_le_orthogonal inf_le_right]
  have hdimW : Module.finrank 𝕜 W = Module.finrank 𝕜 W' + Module.finrank 𝕜 W₁ := by
    rw [← sup_inf_orthogonal_eq hW₁, finrank_sup_of_le_orthogonal inf_le_right]
  have hS₁le : Module.finrank 𝕜 W' + Module.finrank 𝕜 U₁ + Module.finrank 𝕜 W₁ ≤ N := by
    rw [add_assoc, ← finrank_sup_of_le_orthogonal hU₁W₁,
      ← finrank_sup_of_le_orthogonal hW'orth, ← hN]
    exact Submodule.finrank_le _
  have hS₂le : Module.finrank 𝕜 U' + Module.finrank 𝕜 U₁ + Module.finrank 𝕜 W₁ ≤ N := by
    rw [add_assoc, ← finrank_sup_of_le_orthogonal hU₁W₁,
      ← finrank_sup_of_le_orthogonal hU'orth, ← hN]
    exact Submodule.finrank_le _
  dsimp only [m₂, m₁]
  omega

/-- Majorization relation for the sum of two orthogonal projections with orthogonal components:
if $U_1 \subseteq U$, $W_1 \subseteq W$, $U_1 \perp W$, and $W_1 \perp U$, then
$\lambda(P_U + P_W) \preceq (2, \ldots, 2, 1, \ldots, 1, 0, \ldots, 0)$, where $2$ appears
$m_2 = \min(\dim U - \dim U_1, \dim W - \dim W_1)$ times and $1$ appears
$m_1 = \dim U + \dim W - 2 m_2$ times. -/
theorem two_proj_majorizedBy_of_orth_subspaces
    {N : ℕ} (hN : Module.finrank 𝕜 E = N)
    (U W U₁ W₁ : Submodule 𝕜 E)
    (hU₁ : U₁ ≤ U) (hW₁ : W₁ ≤ W) (hU₁W : U₁ ≤ Wᗮ) (hW₁U : W₁ ≤ Uᗮ) :
    let m₂ := min (Module.finrank 𝕜 U - Module.finrank 𝕜 U₁)
      (Module.finrank 𝕜 W - Module.finrank 𝕜 W₁)
    let m₁ := Module.finrank 𝕜 U + Module.finrank 𝕜 W - 2 * m₂
    TauCeti.MajorizedBy
      ((U.starProjection_isSymmetric.add W.starProjection_isSymmetric).eigenvalues hN)
      (twoOneZeroProfile N m₂ m₁) := by
  intro m₂ m₁
  let U' : Submodule 𝕜 E := U ⊓ U₁ᗮ
  let W' : Submodule 𝕜 E := W ⊓ W₁ᗮ
  have hU₁W₁ : U₁ ≤ W₁ᗮ := le_trans hU₁W (Submodule.orthogonal_le hW₁)
  have hU'orth : U' ≤ (U₁ ⊔ W₁)ᗮ :=
    le_orthogonal_sup inf_le_right (le_trans inf_le_left (le_orthogonal_comm hW₁U))
  have hW'orth : W' ≤ (U₁ ⊔ W₁)ᗮ :=
    le_orthogonal_sup (le_trans inf_le_left (le_orthogonal_comm hU₁W)) inf_le_right
  have hUsup : U' ⊔ U₁ = U := sup_inf_orthogonal_eq hU₁
  have hWsup : W' ⊔ W₁ = W := sup_inf_orthogonal_eq hW₁
  have hdimU : Module.finrank 𝕜 U = Module.finrank 𝕜 U' + Module.finrank 𝕜 U₁ := by
    rw [← hUsup, finrank_sup_of_le_orthogonal inf_le_right]
  have hdimW : Module.finrank 𝕜 W = Module.finrank 𝕜 W' + Module.finrank 𝕜 W₁ := by
    rw [← hWsup, finrank_sup_of_le_orthogonal inf_le_right]
  have hdimS₁ : Module.finrank 𝕜 (W' ⊔ (U₁ ⊔ W₁) : Submodule 𝕜 E) =
      Module.finrank 𝕜 W' + Module.finrank 𝕜 U₁ + Module.finrank 𝕜 W₁ := by
    rw [finrank_sup_of_le_orthogonal hW'orth, finrank_sup_of_le_orthogonal hU₁W₁, add_assoc]
  have hdimS₂ : Module.finrank 𝕜 (U' ⊔ (U₁ ⊔ W₁) : Submodule 𝕜 E) =
      Module.finrank 𝕜 U' + Module.finrank 𝕜 U₁ + Module.finrank 𝕜 W₁ := by
    rw [finrank_sup_of_le_orthogonal hU'orth, finrank_sup_of_le_orthogonal hU₁W₁, add_assoc]
  have hmle : m₂ + m₁ ≤ N := finrank_orth_profile_le hN U W U₁ W₁ hU₁ hW₁ hU₁W hW₁U
  have hPU : U.starProjection.toLinearMap =
      U'.starProjection.toLinearMap + U₁.starProjection.toLinearMap :=
    (starProjection_eq_of_eq hUsup.symm).trans (starProjection_sup_of_le_orthogonal inf_le_right)
  have hPW : W.starProjection.toLinearMap =
      W'.starProjection.toLinearMap + W₁.starProjection.toLinearMap :=
    (starProjection_eq_of_eq hWsup.symm).trans (starProjection_sup_of_le_orthogonal inf_le_right)
  have hsplit1 : U.starProjection.toLinearMap + W.starProjection.toLinearMap =
      U'.starProjection.toLinearMap + (W' ⊔ (U₁ ⊔ W₁)).starProjection.toLinearMap := by
    rw [hPU, hPW, starProjection_sup_of_le_orthogonal hW'orth,
      starProjection_sup_of_le_orthogonal hU₁W₁]
    abel
  have hsplit2 : U.starProjection.toLinearMap + W.starProjection.toLinearMap =
      W'.starProjection.toLinearMap + (U' ⊔ (U₁ ⊔ W₁)).starProjection.toLinearMap := by
    rw [hPU, hPW, starProjection_sup_of_le_orthogonal hU'orth,
      starProjection_sup_of_le_orthogonal hU₁W₁]
    abel
  have hUW := U.starProjection_isSymmetric.add W.starProjection_isSymmetric
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_def,
    TauCeti.decSort_eq_self_of_antitone (hUW.eigenvalues_antitone hN),
    TauCeti.decSort_eq_self_of_antitone (twoOneZeroProfile_antitone N m₂ m₁),
    sum_eigenvalues_eq_re_trace hUW hN, sum_twoOneZeroProfile hmle]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k,
      prefixSum_twoOneZeroProfile N m₂ m₁ (Nat.min_le_right k N)]
    set k' := min k N
    have hk' : k' ≤ N := Nat.min_le_right k N
    rw [← topEigSum_def]
    rcases le_total (Module.finrank 𝕜 U') (Module.finrank 𝕜 W') with hle | hle
    · rw [topEigSum_congr hsplit1 hUW
        (U'.starProjection_isSymmetric.add (W' ⊔ (U₁ ⊔ W₁)).starProjection_isSymmetric) hN k']
      refine le_trans (topEigSum_starProjection_add_le U' (W' ⊔ (U₁ ⊔ W₁)) hN hk') ?_
      rw [hdimS₁]
      norm_cast
      omega
    · rw [topEigSum_congr hsplit2 hUW
        (W'.starProjection_isSymmetric.add (U' ⊔ (U₁ ⊔ W₁)).starProjection_isSymmetric) hN k']
      refine le_trans (topEigSum_starProjection_add_le W' (U' ⊔ (U₁ ⊔ W₁)) hN hk') ?_
      rw [hdimS₂]
      norm_cast
      omega
  · rw [map_add, map_add, re_trace_starProjection U, re_trace_starProjection W]
    norm_cast
    omega

end OrthogonalProjectionMajorization

/-! ### 2. Majorization for Sums of Downward-Closed Product-Basis Projectors -/

section ProjectorSumMajorization

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma finrank_span_image_orthonormalBasis {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι]
    (B : OrthonormalBasis ι 𝕜 E) (S : Finset ι) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (B '' (S : Set ι))) = S.card := by
  have hcomp : LinearIndependent 𝕜 (fun x : {i : ι // i ∈ S} ↦ B x.1) :=
    B.toBasis.linearIndependent.comp (fun x : {i : ι // i ∈ S} ↦ x.1) Subtype.val_injective
  have hrange : Set.range (fun x : {i : ι // i ∈ S} ↦ B x.1) = B '' (S : Set ι) := by
    ext v; simp
  rw [← hrange, finrank_span_eq_card hcomp, Fintype.card_coe]

private lemma span_image_le_orthogonal_of_disjoint {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι]
    (B : OrthonormalBasis ι 𝕜 E) {S T : Finset ι} (hST : Disjoint S T) :
    Submodule.span 𝕜 (B '' (T : Set ι)) ≤ (Submodule.span 𝕜 (B '' (S : Set ι)))ᗮ := by
  rw [Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  intro u hu
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
  rintro _ ⟨i, hi, rfl⟩
  exact B.orthonormal.2 (fun h ↦ Finset.disjoint_left.mp hST hi (h ▸ hj))

private lemma prodOrthonormalBasis_image_eq_piTensorProduct {n : ℕ} {d : Fin n → ℕ}
    (c : ∀ i : Fin n, OrthonormalBasis (Fin (d i)) 𝕜 (EuclideanSpace 𝕜 (Fin (d i))))
    (S : Set (∀ i : Fin n, Fin (d i))) :
    prodOrthonormalBasis 𝕜 d c '' S =
      Basis.piTensorProduct (fun i ↦ (c i).toBasis) '' S := by
  ext v
  simp only [Set.mem_image]
  constructor <;> rintro ⟨p, hp, rfl⟩ <;> refine ⟨p, hp, ?_⟩
  · rw [prodOrthonormalBasis_apply, Basis.piTensorProduct_apply]; rfl
  · rw [prodOrthonormalBasis_apply, Basis.piTensorProduct_apply]; rfl

private lemma finrank_span_prodOrthonormalBasis_inf_ge {n : ℕ} {d : Fin n → ℕ}
    (a b : ∀ i : Fin n, OrthonormalBasis (Fin (d i)) 𝕜 (EuclideanSpace 𝕜 (Fin (d i))))
    (Ω Υ : Finset (∀ i : Fin n, Fin (d i)))
    (hΩ : IsLowerSet (Ω : Set (∀ i : Fin n, Fin (d i))))
    (hΥ : IsUpperSet (Υ : Set (∀ i : Fin n, Fin (d i)))) :
    (Ω ∩ Υ).card ≤
      Module.finrank 𝕜
        ((Submodule.span 𝕜 (prodOrthonormalBasis 𝕜 d a '' (Ω : Set _)) ⊓
          Submodule.span 𝕜 (prodOrthonormalBasis 𝕜 d b '' (Υ : Set _))) :
          Submodule 𝕜 (TensorSpace 𝕜 d)) := by
  have hbound := finrank_span_lower_inf_span_upper_ge
    (fun i ↦ (a i).toBasis) (fun i ↦ (b i).toBasis) Ω Υ hΩ hΥ
  have h1 := prodOrthonormalBasis_image_eq_piTensorProduct a (Ω : Set _)
  have h2 := prodOrthonormalBasis_image_eq_piTensorProduct b (Υ : Set _)
  rwa [← h1, ← h2] at hbound

private lemma eigenvalues_stdProdBasis_proj_sum {n : ℕ} {d : Fin n → ℕ}
    (ΩA ΩB : Finset (∀ i : Fin n, Fin (d i))) :
    (((isSymmetric_basisSubsetProj (stdProdBasis 𝕜 d) ΩA).add
      (isSymmetric_basisSubsetProj (stdProdBasis 𝕜 d) ΩB)).eigenvalues
        (finrank_tensorSpace 𝕜 d)) =
      twoOneZeroProfile (∏ i : Fin n, d i) (ΩA ∩ ΩB).card
        ((ΩA \ ΩB).card + (ΩB \ ΩA).card) := by
  classical
  let ι := ∀ i : Fin n, Fin (d i)
  let N := ∏ i : Fin n, d i
  let c : ι → ℝ := fun p ↦ (if p ∈ ΩA then 1 else 0) + (if p ∈ ΩB then 1 else 0)
  let e : Fin N ≃ ι := (Fintype.equivFinOfCardEq (by simp [ι, N])).symm
  have hdiag : ∀ p : ι,
      (basisSubsetProj (stdProdBasis 𝕜 d) ΩA + basisSubsetProj (stdProdBasis 𝕜 d) ΩB)
        (stdProdBasis 𝕜 d p) = (c p : 𝕜) • stdProdBasis 𝕜 d p := by
    intro p
    rw [LinearMap.add_apply, basisSubsetProj_eq_diagOp, basisSubsetProj_eq_diagOp,
      diagOp_apply_basis, diagOp_apply_basis, ← add_smul, ← RCLike.ofReal_add]
  rw [eigenvalues_eq_decSort_of_diag _ (finrank_tensorSpace 𝕜 d) (stdProdBasis 𝕜 d) c hdiag e]
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (c ∘ e)
  have hvals : ∀ i : Fin N, TauCeti.decSort (c ∘ e) i = 2 ∨ TauCeti.decSort (c ∘ e) i = 1 ∨
      TauCeti.decSort (c ∘ e) i = 0 := by
    intro i
    rw [congrFun hσ i]
    dsimp only [Function.comp_apply, c]
    split_ifs <;> norm_num
  rw [antitone_eq_twoOneZeroProfile (TauCeti.decSort_antitone (c ∘ e)) hvals]
  congr 1
  · refine Finset.card_bij (fun i _ ↦ e (σ i)) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ σ.injective (e.injective h)) (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [congrFun hσ i, Function.comp_apply, Function.comp_apply] at hi
      dsimp only [c] at hi
      rw [Finset.mem_inter]
      by_contra h
      split_ifs at hi <;> first | tauto | norm_num at hi
    · refine ⟨σ.symm (e.symm p), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [congrFun hσ, Function.comp_apply, Function.comp_apply,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rcases Finset.mem_inter.mp hp with ⟨hpA, hpB⟩
      simp [c, hpA, hpB]
      norm_num
  · have hdisj : Disjoint (ΩA \ ΩB) (ΩB \ ΩA) :=
      Finset.disjoint_left.mpr fun p hpA hpB ↦
        (Finset.mem_sdiff.mp hpA).2 (Finset.mem_sdiff.mp hpB).1
    rw [← Finset.card_union_of_disjoint hdisj]
    refine Finset.card_bij (fun i _ ↦ e (σ i)) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ σ.injective (e.injective h)) (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [congrFun hσ i, Function.comp_apply, Function.comp_apply] at hi
      dsimp only [c] at hi
      simp only [Finset.mem_union, Finset.mem_sdiff]
      by_contra h
      split_ifs at hi <;> first | tauto | norm_num at hi
    · refine ⟨σ.symm (e.symm p), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [congrFun hσ, Function.comp_apply, Function.comp_apply,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rcases Finset.mem_union.mp hp with hp | hp
      · rcases Finset.mem_sdiff.mp hp with ⟨hpA, hpB⟩; simp [c, hpA, hpB]
      · rcases Finset.mem_sdiff.mp hp with ⟨hpB, hpA⟩; simp [c, hpA, hpB]

private lemma majorizedBy_of_orth_subspaces_and_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {N : ℕ} (hN : Module.finrank 𝕜 E = N)
    (U W U₁ W₁ : Submodule 𝕜 E)
    (hU₁ : U₁ ≤ U) (hW₁ : W₁ ≤ W) (hU₁W : U₁ ≤ Wᗮ) (hW₁U : W₁ ≤ Uᗮ)
    {a b sa sb inter : ℕ}
    (hdimU : Module.finrank 𝕜 U = a) (hdimW : Module.finrank 𝕜 W = b)
    (hdimU₁ : sa ≤ Module.finrank 𝕜 U₁)
    (hcardA : sa + inter = a) (hcardB : sb + inter = b)
    (hcard_union : inter + (sa + sb) ≤ N) :
    TauCeti.MajorizedBy
      ((U.starProjection_isSymmetric.add W.starProjection_isSymmetric).eigenvalues hN)
      (twoOneZeroProfile N inter (sa + sb)) := by
  have hmaj_proj := two_proj_majorizedBy_of_orth_subspaces hN U W U₁ W₁ hU₁ hW₁ hU₁W hW₁U
  have hm_le_N := finrank_orth_profile_le hN U W U₁ W₁ hU₁ hW₁ hU₁W hW₁U
  refine TauCeti.MajorizedBy.trans hmaj_proj ?_
  refine majorizedBy_twoOneZeroProfile_of_le hm_le_N hcard_union ?_ ?_
  · have h1 : Module.finrank 𝕜 U - Module.finrank 𝕜 U₁ ≤ inter := by omega
    exact le_trans (Nat.min_le_left _ _) h1
  · omega

/-- Majorization relation for sums of two downward-closed tensor-product basis projectors:
for any orthonormal product bases $\ket{\mathbf{a}_x}, \ket{\mathbf{b}_x}$ and downward-closed
subsets $\Omega^{(A)}, \Omega^{(B)} \subseteq \prod_{i=1}^n \mathrm{Fin}(d_i)$,
$\lambda(\sum_{x \in \Omega^{(A)}} \ket{\mathbf{a}_x}\bra{\mathbf{a}_x} +
  \sum_{x \in \Omega^{(B)}} \ket{\mathbf{b}_x}\bra{\mathbf{b}_x}) \preceq
\lambda(\sum_{x \in \Omega^{(A)}} \ket{\mathbf{e}_x}\bra{\mathbf{e}_x} +
  \sum_{x \in \Omega^{(B)}} \ket{\mathbf{e}_x}\bra{\mathbf{e}_x})$. -/
theorem theorem_majorization_for_proj_sum
    {n : ℕ} {d : Fin n → ℕ}
    (a b : ∀ i : Fin n, OrthonormalBasis (Fin (d i)) 𝕜 (EuclideanSpace 𝕜 (Fin (d i))))
    (ΩA ΩB : Finset (∀ i : Fin n, Fin (d i)))
    (hΩA : IsLowerSet (ΩA : Set (∀ i : Fin n, Fin (d i))))
    (hΩB : IsLowerSet (ΩB : Set (∀ i : Fin n, Fin (d i)))) :
    TauCeti.MajorizedBy
      (((isSymmetric_basisSubsetProj (prodOrthonormalBasis 𝕜 d a) ΩA).add
        (isSymmetric_basisSubsetProj (prodOrthonormalBasis 𝕜 d b) ΩB)).eigenvalues
          (finrank_tensorSpace 𝕜 d))
      (((isSymmetric_basisSubsetProj (stdProdBasis 𝕜 d) ΩA).add
        (isSymmetric_basisSubsetProj (stdProdBasis 𝕜 d) ΩB)).eigenvalues
          (finrank_tensorSpace 𝕜 d)) := by
  let Ba := prodOrthonormalBasis 𝕜 d a
  let Bb := prodOrthonormalBasis 𝕜 d b
  let ΥA : Finset (∀ i : Fin n, Fin (d i)) := ΩAᶜ
  let ΥB : Finset (∀ i : Fin n, Fin (d i)) := ΩBᶜ
  let U : Submodule 𝕜 (TensorSpace 𝕜 d) := Submodule.span 𝕜 (Ba '' (ΩA : Set _))
  let W : Submodule 𝕜 (TensorSpace 𝕜 d) := Submodule.span 𝕜 (Bb '' (ΩB : Set _))
  let U₁ : Submodule 𝕜 (TensorSpace 𝕜 d) := U ⊓ Submodule.span 𝕜 (Bb '' (ΥB : Set _))
  let W₁ : Submodule 𝕜 (TensorSpace 𝕜 d) := Submodule.span 𝕜 (Ba '' (ΥA : Set _)) ⊓ W
  have hU₁ : U₁ ≤ U := inf_le_left
  have hW₁ : W₁ ≤ W := inf_le_right
  have hdisjB : Disjoint ΩB ΥB :=
    Finset.disjoint_left.mpr fun _ hx hxc ↦ Finset.mem_compl.mp hxc hx
  have hdisjA : Disjoint ΩA ΥA :=
    Finset.disjoint_left.mpr fun _ hx hxc ↦ Finset.mem_compl.mp hxc hx
  have hU₁W : U₁ ≤ Wᗮ :=
    le_trans inf_le_right (span_image_le_orthogonal_of_disjoint Bb hdisjB)
  have hW₁U : W₁ ≤ Uᗮ :=
    le_trans inf_le_left (span_image_le_orthogonal_of_disjoint Ba hdisjA)
  have hΩBc : IsUpperSet (ΥB : Set (∀ i : Fin n, Fin (d i))) := by
    rw [show (ΥB : Set (∀ i : Fin n, Fin (d i))) = (ΩB : Set _)ᶜ from Finset.coe_compl ΩB]
    exact hΩB.compl
  have hsdiffA : ΩA \ ΩB = ΩA ∩ ΥB := by
    ext p; simp [ΥB]
  have hdimU₁ : (ΩA \ ΩB).card ≤ Module.finrank 𝕜 U₁ := by
    rw [hsdiffA]
    exact finrank_span_prodOrthonormalBasis_inf_ge a b ΩA ΥB hΩA hΩBc
  have hdimU : Module.finrank 𝕜 U = ΩA.card := finrank_span_image_orthonormalBasis Ba ΩA
  have hdimW : Module.finrank 𝕜 W = ΩB.card := finrank_span_image_orthonormalBasis Bb ΩB
  have heq_op :
      basisSubsetProj Ba ΩA + basisSubsetProj Bb ΩB =
        U.starProjection.toLinearMap + W.starProjection.toLinearMap := by
    rw [basisSubsetProj_eq_starProjection, basisSubsetProj_eq_starProjection]
  rw [eigenvalues_congr heq_op
      ((isSymmetric_basisSubsetProj Ba ΩA).add (isSymmetric_basisSubsetProj Bb ΩB))
      (U.starProjection_isSymmetric.add W.starProjection_isSymmetric) (finrank_tensorSpace 𝕜 d),
    eigenvalues_stdProdBasis_proj_sum ΩA ΩB]
  have hcardA : (ΩA \ ΩB).card + (ΩA ∩ ΩB).card = ΩA.card :=
    Finset.card_sdiff_add_card_inter ΩA ΩB
  have hcardB : (ΩB \ ΩA).card + (ΩA ∩ ΩB).card = ΩB.card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter ΩB ΩA
  have hcard_union : (ΩA ∩ ΩB).card + ((ΩA \ ΩB).card + (ΩB \ ΩA).card) ≤ ∏ i : Fin n, d i := by
    have hdisj : Disjoint (ΩA \ ΩB) (ΩB \ ΩA) :=
      Finset.disjoint_left.mpr fun p hpA hpB ↦
        (Finset.mem_sdiff.mp hpA).2 (Finset.mem_sdiff.mp hpB).1
    have hdisj2 : Disjoint (ΩA ∩ ΩB) ((ΩA \ ΩB) ∪ (ΩB \ ΩA)) := by
      refine Finset.disjoint_left.mpr fun p hp2 hp1 ↦ ?_
      rcases Finset.mem_inter.mp hp2 with ⟨hpA, hpB⟩
      rcases Finset.mem_union.mp hp1 with hp | hp
      · exact (Finset.mem_sdiff.mp hp).2 hpB
      · exact (Finset.mem_sdiff.mp hp).2 hpA
    have hunion : (ΩA ∩ ΩB) ∪ ((ΩA \ ΩB) ∪ (ΩB \ ΩA)) = ΩA ∪ ΩB := by
      ext p; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_union_of_disjoint hdisj2, hunion]
    simpa using Finset.card_le_univ (ΩA ∪ ΩB)
  exact majorizedBy_of_orth_subspaces_and_bounds (finrank_tensorSpace 𝕜 d) U W U₁ W₁
    hU₁ hW₁ hU₁W hW₁U hdimU hdimW hdimU₁ hcardA hcardB hcard_union

end ProjectorSumMajorization

/-! ### 3. Main Theorem and Non-Vacuity Witness -/

section MainTheorem

/-- Operator-rearrangement form of the tensor-product eigenvalue majorization theorem over any
`[RCLike 𝕜]`: for positive operators $A_i, B_i$ on $\mathbb{K}^{d_i}$,
$\lambda(\bigotimes_{i=1}^n A_i + \bigotimes_{i=1}^n B_i) \preceq
 \lambda(\bigotimes_{i=1}^n A_i^\downarrow + \bigotimes_{i=1}^n B_i^\downarrow)$. -/
theorem theorem_main_tensor_psd_majorization_sortedOp
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {d : Fin n → ℕ}
    {A B : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsPositive)
    (hB : ∀ i : Fin n, (B i).IsPositive) :
    TauCeti.MajorizedBy
      (((isSymmetric_piTensorProductMap 𝕜 d fun i ↦ (hA i).isSymmetric).add
        (isSymmetric_piTensorProductMap 𝕜 d fun i ↦ (hB i).isSymmetric)).eigenvalues
          (finrank_tensorSpace 𝕜 d))
      (((isSymmetric_piTensorProductMap 𝕜 d fun i ↦ isSymmetric_sortedOp (hA i).isSymmetric).add
        (isSymmetric_piTensorProductMap 𝕜 d fun i ↦
          isSymmetric_sortedOp (hB i).isSymmetric)).eigenvalues
          (finrank_tensorSpace 𝕜 d)) :=
  majorizedBy_tensor_add_sortedOp hA hB theorem_majorization_for_proj_sum

/-- Main theorem of Alhejji–Kelson-Packer (`arXiv:2607.07913`) over any `[RCLike 𝕜]`:
for positive semidefinite operators $A_1, \ldots, A_n$ and $B_1, \ldots, B_n$ acting on
$\mathbb{K}^{d_1}, \ldots, \mathbb{K}^{d_n}$,
$\lambda(\bigotimes_{i=1}^n A_i + \bigotimes_{i=1}^n B_i) \preceq
 \bigotimes_{i=1}^n \lambda(A_i) + \bigotimes_{i=1}^n \lambda(B_i)$. -/
theorem theorem_main_tensor_psd_majorization
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {d : Fin n → ℕ}
    {A B : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsPositive)
    (hB : ∀ i : Fin n, (B i).IsPositive)
    (e : Fin (∏ i : Fin n, d i) ≃ (∀ i : Fin n, Fin (d i))) :
    TauCeti.MajorizedBy
      (((isSymmetric_piTensorProductMap 𝕜 d fun i ↦ (hA i).isSymmetric).add
        (isSymmetric_piTensorProductMap 𝕜 d fun i ↦ (hB i).isSymmetric)).eigenvalues
          (finrank_tensorSpace 𝕜 d))
      ((fun p ↦ tensorEigVec (fun i ↦ (hA i).isSymmetric) p +
        tensorEigVec (fun i ↦ (hB i).isSymmetric) p) ∘ e) :=
  majorizedBy_tensor_add_tensorEigVec hA hB theorem_majorization_for_proj_sum e

/-- Complex specialization of the main theorem of Alhejji–Kelson-Packer (`arXiv:2607.07913`):
for positive semidefinite operators $A_i, B_i$ on $\mathbb{C}^{d_i}$,
$\lambda(\bigotimes_{i=1}^n A_i + \bigotimes_{i=1}^n B_i) \preceq
 \bigotimes_{i=1}^n \lambda(A_i) + \bigotimes_{i=1}^n \lambda(B_i)$. -/
theorem theorem_main_tensor_psd_majorization_complex
    {n : ℕ} {d : Fin n → ℕ}
    {A B : ∀ i : Fin n, EuclideanSpace ℂ (Fin (d i)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsPositive)
    (hB : ∀ i : Fin n, (B i).IsPositive)
    (e : Fin (∏ i : Fin n, d i) ≃ (∀ i : Fin n, Fin (d i))) :
    TauCeti.MajorizedBy
      (((isSymmetric_piTensorProductMap ℂ d fun i ↦ (hA i).isSymmetric).add
        (isSymmetric_piTensorProductMap ℂ d fun i ↦ (hB i).isSymmetric)).eigenvalues
          (finrank_tensorSpace ℂ d))
      ((fun p ↦ tensorEigVec (fun i ↦ (hA i).isSymmetric) p +
        tensorEigVec (fun i ↦ (hB i).isSymmetric) p) ∘ e) :=
  theorem_main_tensor_psd_majorization hA hB e

/-- Non-vacuity witness on $\mathbb{C}^2 \otimes \mathbb{C}^2$: there exist non-commuting
positive semidefinite operators $A_1, A_2$ and $B_1, B_2$ on $\mathbb{C}^2$ satisfying all
hypotheses and the conclusion of `theorem_main_tensor_psd_majorization_complex`. -/
theorem nonvacuity_main_theorem_qubit_pair :
    ∃ (A B : ∀ _ : Fin 2, EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (hA : ∀ i : Fin 2, (A i).IsPositive)
      (hB : ∀ i : Fin 2, (B i).IsPositive),
      (∀ i : Fin 2, A i ∘ₗ B i ≠ B i ∘ₗ A i) ∧
      ∀ e : Fin (∏ _ : Fin 2, 2) ≃ (∀ _ : Fin 2, Fin 2),
        TauCeti.MajorizedBy
          (((isSymmetric_piTensorProductMap ℂ (fun _ : Fin 2 ↦ 2) fun i ↦ (hA i).isSymmetric).add
            (isSymmetric_piTensorProductMap ℂ (fun _ : Fin 2 ↦ 2)
              fun i ↦ (hB i).isSymmetric)).eigenvalues
              (finrank_tensorSpace ℂ (fun _ : Fin 2 ↦ 2)))
          ((fun p ↦ tensorEigVec (fun i ↦ (hA i).isSymmetric) p +
            tensorEigVec (fun i ↦ (hB i).isSymmetric) p) ∘ e) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let P₀ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    diagOp b (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0)
  let v : EuclideanSpace ℂ (Fin 2) := b 0 + b 1
  let P₁ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (InnerProductSpace.rankOne ℂ v v).toLinearMap
  have hP₀ : P₀.IsPositive :=
    isPositive_diagOp b fun j ↦ by split_ifs <;> norm_num
  have hP₁ : P₁.IsPositive := by
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [P₁, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
        inner_smul_left, inner_smul_right, inner_conj_symm]
      ring
    · simp only [P₁, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
        inner_smul_left]
      rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      exact sq_nonneg _
  have hne : P₀ ∘ₗ P₁ ≠ P₁ ∘ₗ P₀ := by
    intro hcomm
    have hval := congrArg (fun T ↦ T (b 0)) hcomm
    have hv0 : ⟪v, b 0⟫_ℂ = 1 := by
      simp only [v, inner_add_left, inner_self_eq_norm_sq_to_K, b.orthonormal.1 0,
        b.orthonormal.2 (show (1 : Fin 2) ≠ 0 by decide)]
      simp
    have hP1b0 : P₁ (b 0) = v := by
      simp only [P₁, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, hv0, one_smul]
    have hP0b0 : P₀ (b 0) = b 0 := by
      simp only [P₀, diagOp_apply_basis, ↓reduceIte, RCLike.ofReal_one, one_smul]
    have hP0b1 : P₀ (b 1) = 0 := by
      simp only [P₀, diagOp_apply_basis, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        RCLike.ofReal_zero, zero_smul]
    have hLHS : (P₀ ∘ₗ P₁) (b 0) = b 0 := by
      rw [LinearMap.comp_apply, hP1b0, show v = b 0 + b 1 from rfl, map_add, hP0b0, hP0b1,
        add_zero]
    have hRHS : (P₁ ∘ₗ P₀) (b 0) = b 0 + b 1 := by
      rw [LinearMap.comp_apply, hP0b0, hP1b0]
    rw [hLHS, hRHS] at hval
    have hb1 : b 1 = 0 := by
      have := congrArg (fun x ↦ x - b 0) hval
      simpa using this.symm
    have hnorm := congrArg norm hb1
    rw [b.orthonormal.1 1, norm_zero] at hnorm
    norm_num at hnorm
  exact ⟨fun _ ↦ P₀, fun _ ↦ P₁, fun _ ↦ hP₀, fun _ ↦ hP₁, fun _ ↦ hne,
    fun e ↦ theorem_main_tensor_psd_majorization_complex (fun _ ↦ hP₀) (fun _ ↦ hP₁) e⟩

end MainTheorem

end Papers.arxiv_2607_07913
