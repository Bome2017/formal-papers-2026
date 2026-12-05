module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliseo Sarmiento-Rosales, José Alberto
   Guzmán-Vega, Juan Carlos Jiménez-Cervantes, "Generalized Hamming Weights of AJ-Gorenstein
   One-Point Codes", arXiv:2608.29508 (v1), https://arxiv.org/abs/2608.29508v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29508.InjectiveDiagram
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Nested Basis Sequences and Rank-Flag Propagation

Formalization of Section 4.5 of `arXiv:2608.29508v1`: nested basis sequences `(f_j)` for the
one-point Riemann–Roch flag `L(λ_j Q)` (`λ_j < n`), nested coordinate maps `φ_j : ι → (Fin j → k)`,
diagonal zero-diagram entries `A_j^{(d)} = M_{j, j - d}`, diagonal antitonicity and stabilization,
and affine-span rank-flag propagation.

## Main declarations

* `Papers.arxiv_2608_29508.IsNestedBasisSequence`,
  `Papers.arxiv_2608_29508.exists_isNestedBasisSequence`,
  `Papers.arxiv_2608_29508.nestedCoordMap`: nested basis sequences and nested coordinate maps.
* `Papers.arxiv_2608_29508.diagZeroEntry`,
  `Papers.arxiv_2608_29508.diagZeroEntry_ge_and_antitone`,
  `Papers.arxiv_2608_29508.diagZeroEntry_eq_of_eq_succ`,
  `Papers.arxiv_2608_29508.diagZeroEntry_eq_card_of_affineSpan_dim`: diagonal zero entries,
  monotonicity, floor stabilization, and rank-flag propagation.

## Source correspondence

* `gHwAJG1pc.tex` (`arXiv:2608.29508v1`, Section 4.5):
  `\label{subsec:rank-flag-propagation}`, `\label{thm:rank-flag-propagation}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29508

open TauCeti TauCeti.AlgebraicGeometry FunctionField InformationTheory

private lemma linearIndependent_of_comp_subtype {R M ι : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] (p : Submodule R M) {v : ι → p}
    (h : LinearIndependent R (fun i ↦ (v i : M))) : LinearIndependent R v := h.of_comp p.subtype

private lemma pi_eq_sum_single {k : Type*} [Field k] {m : ℕ} (y : Fin m → k) :
    y = ∑ l : Fin m, y l • Pi.single l 1 := by ext l; simp [Finset.sum_apply, Pi.single_apply]

private lemma sum_smul_add_sum_smul {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {s t : ℕ} (w : Fin s → k) (c : Fin s → k) (A : Fin s → Fin t → k) (u₀ : V) (f : Fin t → V) :
    ∑ m : Fin s, w m • (c m • u₀ + ∑ l : Fin t, A m l • f l) =
      (∑ m : Fin s, w m * c m) • u₀ + ∑ l : Fin t, (∑ m : Fin s, w m * A m l) • f l := by
  simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum]; congr 1
  · rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun m _ ↦ (mul_smul _ _ _).symm
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun m _ ↦ (mul_smul _ _ _).symm

section RankFlagPropagation

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

/-- Monotonicity of one-point Riemann–Roch spaces along Weierstrass nongaps `λ_l ≤ λ_j`. -/
theorem mem_riemannRochSpace_weierstrassNongap_of_le (hF : IsFunctionField k F)
    (Q : Place k F) {l j : ℕ} (hlj : l ≤ j) {x : F}
    (hx : x ∈ riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap l))) :
    x ∈ riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j)) :=
  riemannRochSpace_mono (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg Q)
    (Nat.cast_le.mpr ((Q.weierstrassNongap_le_weierstrassNongap_iff hF).mpr hlj))) hx

/-- A nested basis sequence for `L(λ_j Q)` (`λ_j < n`): `f 0 = 1`, `f j ∈ L(λ_j Q)` for all
`j`, and `(f 0, ..., f j)` is linearly independent in `L(λ_j Q)` whenever `λ_j < n`. -/
def IsNestedBasisSequence (hF : IsFunctionField k F) (Q : Place k F) (n : ℕ) (f : ℕ → F) :
    Prop := f 0 = 1 ∧
  ∃ hf : (∀ j : ℕ, f j ∈ riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j))),
    ∀ j : ℕ, Q.weierstrassNongap j < n → LinearIndependent k (fun l : Fin (j + 1) ↦
      (⟨f l.1, mem_riemannRochSpace_weierstrassNongap_of_le hF Q
        (Nat.lt_succ_iff.mp l.2) (hf l.1)⟩ :
        riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j))))

/-- Definitional formula for `IsNestedBasisSequence`. -/
theorem isNestedBasisSequence_def (hF : IsFunctionField k F) (Q : Place k F) (n : ℕ)
    (f : ℕ → F) :
    IsNestedBasisSequence hF Q n f = (f 0 = 1 ∧
      ∃ hf : (∀ j : ℕ, f j ∈ riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j))),
        ∀ j : ℕ, Q.weierstrassNongap j < n → LinearIndependent k (fun l : Fin (j + 1) ↦
          (⟨f l.1, mem_riemannRochSpace_weierstrassNongap_of_le hF Q (Nat.lt_succ_iff.mp l.2)
            (hf l.1)⟩ : riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j))))) := rfl

/-- Initial normalization `f 0 = 1` of a nested basis sequence. -/
theorem IsNestedBasisSequence.zero_eq {hF : IsFunctionField k F} {Q : Place k F} {n : ℕ}
    {f : ℕ → F} (hf : IsNestedBasisSequence hF Q n f) : f 0 = 1 := hf.1

/-- Membership `f j ∈ L(λ_j Q)` for every `j` in a nested basis sequence. -/
theorem IsNestedBasisSequence.mem_riemannRochSpace {hF : IsFunctionField k F} {Q : Place k F}
    {n : ℕ} {f : ℕ → F} (hf : IsNestedBasisSequence hF Q n f) (j : ℕ) :
    f j ∈ riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j)) := hf.2.choose j

/-- Subtype linear independence inside `L(λ_j Q)` for a nested basis sequence. -/
theorem IsNestedBasisSequence.linearIndependent {hF : IsFunctionField k F} {Q : Place k F}
    {n : ℕ} {f : ℕ → F} (hf : IsNestedBasisSequence hF Q n f) {j : ℕ}
    (hj : Q.weierstrassNongap j < n) : LinearIndependent k (fun l : Fin (j + 1) ↦
    (⟨f l.1, mem_riemannRochSpace_weierstrassNongap_of_le hF Q
      (Nat.lt_succ_iff.mp l.2) (hf.mem_riemannRochSpace l.1)⟩ :
      riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j)))) := hf.2.choose_spec j hj

/-- Existence of a nested basis sequence for every function field `F / k`, place `Q`, and
bound `n : ℕ`. -/
theorem exists_isNestedBasisSequence (hF : IsFunctionField k F) (Q : Place k F) (n : ℕ) :
    ∃ f : ℕ → F, IsNestedBasisSequence hF Q n f := by
  let f : ℕ → F := fun j ↦ match j with
    | 0 => 1
    | m + 1 => (Q.exists_ord_eq_neg_weierstrassNongap hF (m + 1)).choose
  have hf_ne : ∀ j : ℕ, f j ≠ 0 := fun j ↦ match j with
    | 0 => one_ne_zero
    | m + 1 => (Q.exists_ord_eq_neg_weierstrassNongap hF (m + 1)).choose_spec.1
  have hf_ord : ∀ j : ℕ, Q.ord (f j) = -(Q.weierstrassNongap j : ℤ) := fun j ↦ match j with
    | 0 => by simp [f]
    | m + 1 => (Q.exists_ord_eq_neg_weierstrassNongap hF (m + 1)).choose_spec.2.1
  have hf_rr : ∀ j : ℕ, f j ∈ riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j)) := by
    intro j; cases j with
    | zero => exact one_mem_riemannRochSpace_onePointDivisor Q (Nat.cast_nonneg _)
    | succ m =>
      have hspec := (Q.exists_ord_eq_neg_weierstrassNongap hF (m + 1)).choose_spec
      rw [onePointDivisor_def, mem_riemannRochSpace_zsmul_ofPoint_iff hspec.1]
      exact ⟨by omega, hspec.2.2⟩
  refine ⟨f, rfl, hf_rr, fun j _ ↦ linearIndependent_of_comp_subtype _
    (Q.linearIndependent_of_injective_ord (fun l ↦ hf_ne l.1) fun l₁ l₂ heq ↦ ?_)⟩
  simp only [hf_ord, neg_inj, Nat.cast_inj] at heq
  exact Fin.ext ((Q.weierstrassNongap_strictMono hF).injective heq)

/-- The nested coordinate map `φ_j : ι → (Fin j → k)` sending `i ↦ (f_1(P_i), ..., f_j(P_i))`. -/
noncomputable def nestedCoordMap (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) (f : ℕ → F)
    (hf : ∀ j : ℕ, f j ∈ riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j)))
    (j : ℕ) : ι → (Fin j → k) := fun (i : ι) (l : Fin j) ↦
  onePointEvalLinearMap Q P hP hPQ (Q.weierstrassNongap (l.1 + 1)) ⟨f (l.1 + 1), hf (l.1 + 1)⟩ i

/-- Definitional formula for `nestedCoordMap`. -/
theorem nestedCoordMap_def (Q : Place k F) (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1)
    (hPQ : ∀ i, P i ≠ Q) (f : ℕ → F)
    (hf : ∀ j : ℕ, f j ∈ riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j))) (j : ℕ) :
    nestedCoordMap Q P hP hPQ f hf j = fun (i : ι) (l : Fin j) ↦
      onePointEvalLinearMap Q P hP hPQ (Q.weierstrassNongap (l.1 + 1))
        ⟨f (l.1 + 1), hf (l.1 + 1)⟩ i := rfl

/-- Coordinatewise application formula for `nestedCoordMap`. -/
@[simp, grind =]
theorem nestedCoordMap_apply (Q : Place k F) (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1)
    (hPQ : ∀ i, P i ≠ Q) (f : ℕ → F)
    (hf : ∀ j : ℕ, f j ∈ riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j)))
    (j : ℕ) (i : ι) (l : Fin j) :
    nestedCoordMap Q P hP hPQ f hf j i l = onePointEvalLinearMap Q P hP hPQ
      (Q.weierstrassNongap (l.1 + 1)) ⟨f (l.1 + 1), hf (l.1 + 1)⟩ i := rfl

/-- The `j`-th entry `A_j^{(d)} = M_{j, j - d}` on the `d`-th diagonal of the zero diagram. -/
noncomputable def diagZeroEntry (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) (d j : ℕ) : ℕ :=
  zeroRowEntry Q P hP hPQ j (j - d)

/-- Definitional formula for `diagZeroEntry`. -/
theorem diagZeroEntry_def (Q : Place k F) (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1)
    (hPQ : ∀ i, P i ≠ Q) (d j : ℕ) :
    diagZeroEntry Q P hP hPQ d j = zeroRowEntry Q P hP hPQ j (j - d) := rfl

/-- Diagonal lower bound and antitonicity: for `d + 1 ≤ j` and `λ_{j + 1} < |ι|`,
`d + 1 ≤ A_{j + 1}^{(d)} ≤ A_j^{(d)}`. -/
theorem diagZeroEntry_ge_and_antitone [Fintype ι] {Q : Place k F} {P : ι → Place k F}
    (hAJ : IsAJGorenstein k F Q P) (d j : ℕ) (hdj : d + 1 ≤ j)
    (hj1 : Q.weierstrassNongap (j + 1) < Fintype.card ι) :
    d + 1 ≤ diagZeroEntry Q P hAJ.degree_eval hAJ.ne_point d (j + 1) ∧
      diagZeroEntry Q P hAJ.degree_eval hAJ.ne_point d (j + 1) ≤
        diagZeroEntry Q P hAJ.degree_eval hAJ.ne_point d j := by
  refine ⟨?_, ?_⟩
  · rw [diagZeroEntry_def]
    have hlow := sub_le_zeroRowEntry hAJ hj1 (s := j + 1 - d) (by omega)
    rwa [show (j + 1) + 1 - (j + 1 - d) = d + 1 by omega] at hlow
  · have hj : Q.weierstrassNongap j < Fintype.card ι := lt_trans
      ((Q.weierstrassNongap_lt_weierstrassNongap_iff hAJ.isFunctionField).mpr (Nat.lt_succ_self j))
      hj1
    have hle : nongapCode Q P hAJ.degree_eval hAJ.ne_point j ≤
        nongapCode Q P hAJ.degree_eval hAJ.ne_point (j + 1) :=
      onePointCode_mono Q P hAJ.degree_eval hAJ.ne_point (Nat.cast_le.mpr
        ((Q.weierstrassNongap_le_weierstrassNongap_iff hAJ.isFunctionField).mpr (Nat.le_succ j)))
    have hdim_j1 : Module.finrank k (nongapCode Q P hAJ.degree_eval hAJ.ne_point (j + 1)) =
        Module.finrank k (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) + 1 := by
      rw [finrank_nongapCode_of_lt_card hAJ hj, finrank_nongapCode_of_lt_card hAJ hj1]
    have hinter := (generalizedCoweight_interlace hle hdim_j1
      (s := j - d) (by omega) (by rw [finrank_nongapCode_of_lt_card hAJ hj]; omega)).1
    rw [diagZeroEntry_def, diagZeroEntry_def, show j + 1 - d = (j - d) + 1 by omega,
      zeroRowEntry_def, zeroRowEntry_def]
    exact hinter

/-- Diagonal stabilization at `d + 1`: if `d + 1 ≤ J`, `A_J^{(d)} = d + 1`, `J ≤ j`, and
`λ_j < |ι|`, then `A_j^{(d)} = d + 1`. -/
theorem diagZeroEntry_eq_of_eq_succ [Fintype ι] {Q : Place k F} {P : ι → Place k F}
    (hAJ : IsAJGorenstein k F Q P) {d J j : ℕ} (hdJ : d + 1 ≤ J)
    (hJ : diagZeroEntry Q P hAJ.degree_eval hAJ.ne_point d J = d + 1) (hJj : J ≤ j)
    (hj : Q.weierstrassNongap j < Fintype.card ι) :
    diagZeroEntry Q P hAJ.degree_eval hAJ.ne_point d j = d + 1 := by
  induction j, hJj using Nat.le_induction with
  | base => exact hJ
  | succ m hJm ih =>
    have hlt := diagZeroEntry_ge_and_antitone hAJ d m (by omega) hj
    have ihm := ih (lt_trans ((Q.weierstrassNongap_lt_weierstrassNongap_iff
      hAJ.isFunctionField).mpr (Nat.lt_succ_self m)) hj); omega

/-- **Rank-flag propagation**: if the affine span of `φ_{J + r}(S)` has constant dimension `d`
for `0 ≤ r ≤ L` and `A_J^{(d)} = |S|`, then `A_{J + r}^{(d)} = |S|` for all `0 ≤ r ≤ L`. -/
theorem diagZeroEntry_eq_card_of_affineSpan_dim [Fintype ι] {Q : Place k F} {P : ι → Place k F}
    (hAJ : IsAJGorenstein k F Q P) {f : ℕ → F}
    (hf : IsNestedBasisSequence hAJ.isFunctionField Q (Fintype.card ι) f)
    (d J L : ℕ) (hdJ : d + 1 ≤ J)
    (hJL : Q.weierstrassNongap (J + L) < Fintype.card ι) (S : Finset ι)
    (haff : ∀ r ≤ L, Module.finrank k (affineSpan k (nestedCoordMap Q P hAJ.degree_eval hAJ.ne_point
      f hf.mem_riemannRochSpace (J + r) '' (S : Set ι))).direction = d)
    (hMJ : diagZeroEntry Q P hAJ.degree_eval hAJ.ne_point d J = S.card) :
    ∀ r ≤ L, diagZeroEntry Q P hAJ.degree_eval hAJ.ne_point d (J + r) = S.card := by
  have hF := hAJ.isFunctionField
  have hlt : ∀ r ≤ L, Q.weierstrassNongap (J + r) < Fintype.card ι := fun r hr ↦ lt_of_le_of_lt
    ((Q.weierstrassNongap_le_weierstrassNongap_iff hF).mpr (Nat.add_le_add_left hr J)) hJL
  obtain ⟨i₀, hi₀⟩ := S.card_pos.mp (by
    have hlow := sub_le_zeroRowEntry hAJ (hlt 0 (Nat.zero_le L)) (s := J - d) (by omega)
    simp only [Nat.add_zero] at hlow
    rw [show J + 1 - (J - d) = d + 1 by omega, ← diagZeroEntry_def, hMJ] at hlow; omega)
  have hantitone : ∀ r ≤ L, diagZeroEntry Q P hAJ.degree_eval hAJ.ne_point d (J + r) ≤ S.card := by
    intro r hr; induction r with
    | zero => simpa using hMJ.le
    | succ r ih => exact ((diagZeroEntry_ge_and_antitone hAJ d (J + r) (by omega)
        (by simpa [Nat.add_assoc] using hlt (r + 1) hr)).2).trans (ih (by omega))
  intro r hr; apply le_antisymm (hantitone r hr)
  let m := J + r
  let φ := nestedCoordMap Q P hAJ.degree_eval hAJ.ne_point f hf.mem_riemannRochSpace m
  let W : Submodule k (Fin m → k) := (affineSpan k (φ '' (S : Set ι))).direction
  have hquot_dim : Module.finrank k ((Fin m → k) ⧸ W) = m - d := by
    have hq := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun, haff r hr] at hq; omega
  let bQ := Module.finBasisOfFinrankEq k ((Fin m → k) ⧸ W) hquot_dim
  let ell : Fin (m - d) → (Fin m → k) →ₗ[k] k := fun α ↦ (bQ.coord α).comp W.mkQ
  let A : Fin (m - d) → Fin m → k := fun α l ↦ ell α (Pi.single l 1)
  have hell_apply : ∀ α y, ell α y = ∑ l : Fin m, A α l * y l := fun α y ↦ by
    conv_lhs => rw [pi_eq_sum_single y]
    rw [map_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  let c : Fin (m - d) → k := fun α ↦ -ell α (φ i₀)
  have hvan_S : ∀ i ∈ S, ∀ α : Fin (m - d), c α + ∑ l : Fin m, A α l * φ i l = 0 := fun i hi α ↦ by
    have hvsub : φ i - φ i₀ ∈ W := AffineSubspace.vsub_mem_direction
      (subset_affineSpan k _ (Set.mem_image_of_mem φ (Finset.mem_coe.mpr hi)))
      (subset_affineSpan k _ (Set.mem_image_of_mem φ (Finset.mem_coe.mpr hi₀)))
    have h0 : ell α (φ i - φ i₀) = 0 := by
      dsimp only [ell]; rw [LinearMap.comp_apply, (W.mkQ_apply _),
        (Submodule.Quotient.mk_eq_zero W).mpr hvsub, map_zero]
    rw [map_sub, hell_apply] at h0; dsimp only [c]; rw [← sub_eq_neg_add]; exact h0
  let V := riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap m))
  let ev := onePointEvalLinearMap Q P hAJ.degree_eval hAJ.ne_point (Q.weierstrassNongap m)
  let u₀ : V := ⟨1, one_mem_riemannRochSpace_onePointDivisor Q (Nat.cast_nonneg _)⟩
  let u : Fin m → V := fun l ↦ ⟨f (l.1 + 1), mem_riemannRochSpace_weierstrassNongap_of_le hF Q
    (by omega) (hf.mem_riemannRochSpace (l.1 + 1))⟩
  have hcons_li : LinearIndependent k (@Fin.cons m (fun _ ↦ V) u₀ u) := by
    have heq : (@Fin.cons m (fun _ ↦ V) u₀ u : Fin (m + 1) → V) = fun l : Fin (m + 1) ↦
        ⟨f l.1, mem_riemannRochSpace_weierstrassNongap_of_le hF Q
          (Nat.lt_succ_iff.mp l.2) (hf.mem_riemannRochSpace l.1)⟩ := by
      ext l : 2; refine Fin.cases hf.zero_eq.symm (fun _ ↦ rfl) l
    rw [heq]; exact hf.linearIndependent (hlt r hr)
  let g : Fin (m - d) → V := fun α ↦ c α • u₀ + ∑ l : Fin m, A α l • u l
  have hg_li : LinearIndependent k g := by
    rw [Fintype.linearIndependent_iff]; intro w hw
    have hexp : (∑ α : Fin (m - d), w α * c α) • u₀ +
        ∑ l : Fin m, (∑ α : Fin (m - d), w α * A α l) • u l = 0 := by
      rw [← hw]; exact (sum_smul_add_sum_smul w c A u₀ u).symm
    let w' : Fin (m + 1) → k := @Fin.cons m (fun _ ↦ k) (∑ α : Fin (m - d), w α * c α)
      (fun l : Fin m ↦ ∑ α : Fin (m - d), w α * A α l)
    have hcol_zero : ∀ l : Fin m, ∑ α : Fin (m - d), w α * A α l = 0 := fun l ↦
      Fintype.linearIndependent_iff.mp hcons_li w'
        (by rw [Fin.sum_univ_succ]; simpa [w'] using hexp) l.succ
    intro α₀; obtain ⟨y, hy⟩ := Submodule.mkQ_surjective W (bQ α₀)
    have h0 : ∑ α : Fin (m - d), w α * ell α y = 0 := by
      simp_rw [hell_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun l _ ↦ by
        rw [show ∑ α : Fin (m - d), w α * (A α l * y l) =
          (∑ α : Fin (m - d), w α * A α l) * y l by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          hcol_zero l, zero_mul]
    simpa [ell, hy, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, eq_comm] using h0
  let T : Submodule k V := Submodule.span k (Set.range g)
  have hS_sub : (S : Set ι) ⊆ vanishingSet Q P hAJ.degree_eval hAJ.ne_point T := by
    rw [vanishingSet_span_range]; intro i hiS α
    change (ev (g α)) i = 0; dsimp only [g]
    rw [map_add, map_smul, map_sum, Pi.add_apply, Pi.smul_apply,
      onePointEvalLinearMap_one Q P hAJ.degree_eval hAJ.ne_point (Nat.cast_nonneg _) i,
      smul_eq_mul, mul_one, Finset.sum_apply,
      show ∑ l : Fin m, (ev (A α l • u l)) i = ∑ l : Fin m, A α l * φ i l from
        Finset.sum_congr rfl fun l _ ↦ by
          rw [map_smul, Pi.smul_apply, smul_eq_mul]; congr 1; dsimp only [ev, φ]
          rw [onePointEvalLinearMap_apply, nestedCoordMap_apply, onePointEvalLinearMap_apply]]
    exact hvan_S i (Finset.mem_coe.mp hiS) α
  calc
    S.card = (S : Set ι).ncard := (Set.ncard_coe_finset S).symm
    _ ≤ (vanishingSet Q P hAJ.degree_eval hAJ.ne_point T).ncard := Set.ncard_le_ncard hS_sub
    _ ≤ zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point m (Module.finrank k T) :=
      ncard_vanishingSet_le_zeroRowEntry hAJ (hlt r hr) T
    _ = diagZeroEntry Q P hAJ.degree_eval hAJ.ne_point d m := by
      rw [finrank_span_eq_card hg_li, Fintype.card_fin, diagZeroEntry_def]

end RankFlagPropagation

end Papers.arxiv_2608_29508
