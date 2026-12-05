module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "On $q$-pre-Lie
   algebras", arXiv:2607.08389v3, https://arxiv.org/abs/2607.08389. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_08389/README.md.
-/

public import PaperLib.Algebra.NonAssociative.DeltaDerivation.Basic
public import Papers.arxiv_2607_08389.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Derivation.Basic

/-!
# Rank-One and Explicit Constructions of $q$-Pre-Lie Algebras (Section 2.1)

This module formalizes the rank-one classification and explicit constructions of $q$-pre-Lie
algebras in Section 2.1 of Chengyang Lu and Yanyong Hong, "On $q$-pre-Lie algebras"
(`arXiv:2607.08389v3`), together with the trivial compatible $2$-pre-Lie half-bracket construction
in Remark 2.2(5).

## Main declarations

* `fgMul`, `isQPreLie_fgMul_iff`, `fgMul_basis_cases`: Proposition `\ref{prop-fg}` (for
  arbitrary dimension `2 ≤ Module.rank k A`, including infinite-dimensional spaces) and
  Corollary `\ref{fgdef-cor}`.
* `qInvDerivationMul`, `isQPreLie_qInvDerivationMul`: construction from $\frac{1}{q}$-derivations
  (`NonAssocRing.IsDeltaDerivation`) on commutative associative algebras (`\cite[Example 5]{Ka}`).
* `symmFormMul`, `isQPreLie_symmFormMul`: construction from a symmetric bilinear form.
* `derivationEltMul`, `derivationScalarMul`, `isQPreLie_derivationEltMul`,
  `isQPreLie_derivationScalarMul`: Proposition `\ref{daozi}` construction from derivations.
* `halfBracketMul`, `isCompatibleQPreLie_two_halfBracketMul`: the trivial compatible
  $2$-pre-Lie multiplication `a ∘ b = (1 / 2) • ⁅a, b⁆` on any Lie algebra over a field with
  `(2 : k) ≠ 0` (Remark 2.2(5)).

## Source correspondence

* `q-pre-Lie_algebras-11-13-Final-1.tex` (`arXiv:2607.08389v3`):
  Section 2.1 (lines 527–622), labels `\label{prop-fg}`, and Remark 2.2(5) (lines 384–388).
-/

public section

namespace Papers.arxiv_2607_08389

open LinearMap

section RankOneConstructions

variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A]

/-- Bilinear product `a ∘ b := f b • a + g a • b` induced by two linear functionals `f, g : A →
k`. -/
def fgMul (f g : A →ₗ[k] k) : A →ₗ[k] A →ₗ[k] A where
  toFun a := f.smulRight a + g a • LinearMap.id
  map_add' a₁ a₂ := by
    ext b
    simp [smul_add, add_smul]
    abel
  map_smul' r a := by
    ext b
    simp [smul_smul, mul_comm]

/-- Evaluation formula for `fgMul`. -/
@[simp] theorem fgMul_apply (f g : A →ₗ[k] k) (a b : A) :
    fgMul f g a b = f b • a + g a • b := by
  unfold fgMul
  rfl

private lemma fgMul_eq_two (f g : A →ₗ[k] k) (a b c : A) :
    fgMul f g (commBracket (fgMul f g) a b) c +
      fgMul f g (commBracket (fgMul f g) b c) a +
      fgMul f g (commBracket (fgMul f g) c a) b = 0 := by
  simp only [commBracket_apply, map_sub, map_add, map_smul, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, fgMul_apply, smul_add, smul_smul]
  module

private lemma fgMul_eq_one_sub (q : k) (f g : A →ₗ[k] k) (a b c : A) :
    fgMul f g (commBracket (fgMul f g) a b) c -
      q • (fgMul f g a (fgMul f g b c) - fgMul f g b (fgMul f g a c)) =
      (((q - 1) • f + g) a * f c) • b + (f b * g a - f a * g b) • c -
        (((q - 1) • f + g) b * f c) • a := by
  simp only [commBracket_apply, map_add, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, fgMul_apply, smul_eq_mul, smul_add, smul_sub,
    sub_smul, smul_smul]
  module

/-- Proposition `\ref{prop-fg}`: Let `2 ≤ dim A` (`2 ≤ Module.rank k A`), `q ≠ 0`, and
`f, g : A →ₗ[k] k`. Then `(A, fgMul f g)` is a $q$-pre-Lie algebra if and only if `f = 0` or
`(q - 1) • f + g = 0`. -/
theorem isQPreLie_fgMul_iff (hdim : 2 ≤ Module.rank k A) (q : k) (hq : q ≠ 0)
    (f g : A →ₗ[k] k) :
    IsQPreLie q (fgMul f g) ↔ f = 0 ∨ (q - 1) • f + g = 0 := by
  rw [isQPreLie_iff]
  constructor
  · intro ⟨_, h1, _⟩
    have hiff : ∀ a b c : A,
        (((q - 1) • f + g) a * f c) • b + (f b * g a - f a * g b) • c -
          (((q - 1) • f + g) b * f c) • a = 0 := fun a b c ↦ by
      rw [← fgMul_eq_one_sub q f g a b c, h1 a b c, sub_self]
    by_cases hf : f = 0
    · exact Or.inl hf
    · right
      have hf_ne : ∃ c : A, f c ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hf (LinearMap.ext hcon)
      obtain ⟨c, hc⟩ := hf_ne
      by_cases hdim3 : 2 < Module.rank k A
      · ext a
        rw [LinearMap.zero_apply]
        have hspan : Submodule.span k ({a, c} : Set A) ≠ ⊤ := by
          intro htop
          have hle : Module.rank k (Submodule.span k ({a, c} : Set A)) ≤ 2 := by
            classical
            refine (rank_span_le _).trans ?_
            have hcard : ({a, c} : Finset A).card ≤ 2 := Finset.card_le_two
            have hmk :
                Cardinal.mk ({a, c} : Set A) = (({a, c} : Finset A).card : Cardinal) := by
              rw [← show (({a, c} : Finset A) : Set A) = {a, c} by simp]
              exact Cardinal.mk_coe_finset
            rw [hmk]
            exact_mod_cast hcard
          rw [htop, rank_top] at hle
          exact not_lt_of_ge hle hdim3
        obtain ⟨b, hb⟩ : ∃ b : A, b ∉ Submodule.span k ({a, c} : Set A) := by
          by_contra hcon
          push Not at hcon
          exact hspan (Submodule.eq_top_iff'.mpr hcon)
        have hbmem : (((q - 1) • f + g) a * f c) • b ∈ Submodule.span k ({a, c} : Set A) := by
          have heq := hiff a b c
          have hsub : (((q - 1) • f + g) a * f c) • b =
              (((q - 1) • f + g) b * f c) • a - (f b * g a - f a * g b) • c :=
            eq_of_sub_eq_zero (by rw [← heq]; abel)
          rw [hsub]
          exact Submodule.sub_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        have hzero : ((q - 1) • f + g) a * f c = 0 := by
          by_contra hmul
          have hb' := Submodule.smul_mem _ (((q - 1) • f + g) a * f c)⁻¹ hbmem
          rw [smul_smul, inv_mul_cancel₀ hmul, one_smul] at hb'
          exact hb hb'
        exact (mul_eq_zero.mp hzero).resolve_right hc
      · have hrank2 : Module.rank k A = 2 := le_antisymm (not_lt.mp hdim3) hdim
        have hfin : FiniteDimensional k A :=
          Module.rank_lt_aleph0_iff.mp (by rw [hrank2]; exact Cardinal.natCast_lt_aleph0)
        have hdim2 : Module.finrank k A = 2 := by
          have := Module.finrank_eq_rank (R := k) (M := A)
          rw [hrank2] at this
          exact_mod_cast this
        let e₁ : A := (f c)⁻¹ • c
        have he₁ : f e₁ = 1 := by simp [e₁, hc]
        have hspan₁ : Submodule.span k ({e₁} : Set A) ≠ ⊤ := by
          intro htop
          have hfin1 : Module.finrank k A ≤ 1 := by
            have := finrank_span_le_card (R := k) ({e₁} : Set A)
            rw [htop, finrank_top] at this
            exact this.trans (by simp)
          omega
        obtain ⟨v, hv⟩ : ∃ v : A, v ∉ Submodule.span k ({e₁} : Set A) := by
          by_contra hcon
          push Not at hcon
          exact hspan₁ (Submodule.eq_top_iff'.mpr hcon)
        let e₂ : A := v - f v • e₁
        have he₂ : f e₂ = 0 := by simp [e₂, he₁]
        have he₂_nmem : e₂ ∉ Submodule.span k ({e₁} : Set A) := by
          intro hmem
          have hvmem : v ∈ Submodule.span k ({e₁} : Set A) := by
            have : v = e₂ + f v • e₁ := by simp [e₂]
            rw [this]
            exact Submodule.add_mem _ hmem
              (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
          exact hv hvmem
        have he₂_ne : e₂ ≠ 0 := fun h0 ↦
          he₂_nmem (h0 ▸ Submodule.zero_mem _)
        have hli : LinearIndependent k ![e₁, e₂] := by
          rw [Fintype.linearIndependent_iff]
          intro α hα i
          have hα' : α 0 • e₁ + α 1 • e₂ = 0 := by
            simpa [Fin.sum_univ_two] using hα
          have hf0 : α 0 = 0 := by
            have := congrArg f hα'
            simpa [he₁, he₂] using this
          have hα1 : α 1 • e₂ = 0 := by
            simpa [hf0] using hα'
          have hf1 : α 1 = 0 := (smul_eq_zero.mp hα1).resolve_right he₂_ne
          fin_cases i
          · exact hf0
          · exact hf1
        have he₁e₂_top : Submodule.span k (Set.range ![e₁, e₂]) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [finrank_span_eq_card hli, Fintype.card_fin, hdim2]
        have h121 := hiff e₁ e₂ e₁
        simp only [he₁, he₂, mul_one, zero_mul, zero_sub] at h121
        have h_eq1 : ((q - 1) • f + g) e₁ = 0 := by
          have hc2 : (((q - 1) • f + g) e₁) • e₂ +
              (-g e₂ - ((q - 1) • f + g) e₂) • e₁ = 0 := by
            rw [← h121]
            module
          have hlin : ∑ i : Fin 2,
              (![(-g e₂ - ((q - 1) • f + g) e₂), ((q - 1) • f + g) e₁] i) •
                (![e₁, e₂] i) = 0 := by
            simpa [Fin.sum_univ_two, add_comm] using hc2
          exact (Fintype.linearIndependent_iff.mp hli) _ hlin 1
        have h122 := hiff e₁ e₂ e₂
        simp only [he₁, he₂, mul_zero, zero_mul, zero_smul, zero_sub,
          one_mul, zero_add, sub_zero, neg_smul, neg_eq_zero] at h122
        have hg2 : g e₂ = 0 := (smul_eq_zero.mp h122).resolve_right he₂_ne
        have h_eq2 : ((q - 1) • f + g) e₂ = 0 := by
          simp [LinearMap.add_apply, LinearMap.smul_apply, he₂, hg2]
        ext a
        rw [LinearMap.zero_apply]
        have ha : a ∈ Submodule.span k (Set.range ![e₁, e₂]) :=
          he₁e₂_top.symm ▸ Submodule.mem_top
        rw [Submodule.mem_span_range_iff_exists_fun] at ha
        obtain ⟨c', rfl⟩ := ha
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
          h_eq1, h_eq2, smul_zero, add_zero]
  · rintro (rfl | hfg)
    · refine ⟨hq, fun a b c ↦ (eq_of_sub_eq_zero ?_).symm, fun a b c ↦ ?_⟩
      · rw [fgMul_eq_one_sub]
        simp
      · rw [fgMul_eq_two, smul_zero]
    · refine ⟨hq, fun a b c ↦ (eq_of_sub_eq_zero ?_).symm, fun a b c ↦ ?_⟩
      · rw [fgMul_eq_one_sub, hfg]
        have hga : g a = -((q - 1) * f a) := by
          have ha := LinearMap.congr_fun hfg a
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            LinearMap.zero_apply] at ha
          exact eq_neg_of_add_eq_zero_right ha
        have hgb : g b = -((q - 1) * f b) := by
          have hb := LinearMap.congr_fun hfg b
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            LinearMap.zero_apply] at hb
          exact eq_neg_of_add_eq_zero_right hb
        simp only [LinearMap.zero_apply, zero_mul, zero_smul, hga, hgb]
        have hfg0 : f b * -((q - 1) * f a) - f a * -((q - 1) * f b) = 0 := by ring
        rw [hfg0, zero_smul, add_zero, sub_zero]
      · rw [fgMul_eq_two, smul_zero]

private lemma exists_dual_basis_of_ne_zero [FiniteDimensional k A]
    [NeZero (Module.finrank k A)] {h : A →ₗ[k] k} (hh : h ≠ 0) :
    ∃ e : Module.Basis (Fin (Module.finrank k A)) k A,
      h (e 0) = 1 ∧ ∀ i : Fin (Module.finrank k A), i ≠ 0 → h (e i) = 0 := by
  have hpos : 0 < Module.finrank k A := Nat.pos_of_ne_zero (NeZero.ne _)
  have hx : ∃ x : A, h x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hh (LinearMap.ext hcon)
  obtain ⟨x, hx⟩ := hx
  let e₀ : A := (h x)⁻¹ • x
  have he₀ : h e₀ = 1 := by simp [e₀, hx]
  let K := LinearMap.ker h
  have hrange : Module.finrank k (LinearMap.range h) = 1 := by
    have htop : LinearMap.range h = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro r
      exact ⟨r • e₀, by simp [he₀]⟩
    rw [htop, finrank_top, Module.finrank_self]
  have hker : Module.finrank k K = Module.finrank k A - 1 := by
    have := LinearMap.finrank_range_add_finrank_ker h
    change Module.finrank k (LinearMap.range h) + Module.finrank k K = Module.finrank k A at this
    rw [hrange] at this
    omega
  let bK := Module.finBasisOfFinrankEq k K hker
  let v : Fin (Module.finrank k A) → A := fun i ↦
    if hi : (i : ℕ) = 0 then e₀ else (bK ⟨(i : ℕ) - 1, by omega⟩ : A)
  have hv0 : h (v 0) = 1 := by simp [v, he₀]
  have hvi : ∀ i : Fin (Module.finrank k A), i ≠ 0 → h (v i) = 0 := by
    intro i hi
    have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
    simp only [v, hi0, ↓reduceDIte]
    exact (bK ⟨(i : ℕ) - 1, by omega⟩).2
  have hli : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsplit : c 0 • v 0 +
        ∑ j : Fin (Module.finrank k A - 1), c ⟨(j : ℕ) + 1, by omega⟩ •
          (bK j : A) = 0 := by
      have hsucc : ∑ k' : Fin (Module.finrank k A), c k' • v k' =
          c 0 • v 0 + ∑ j : Fin (Module.finrank k A - 1),
            c ⟨(j : ℕ) + 1, by omega⟩ • v ⟨(j : ℕ) + 1, by omega⟩ := by
        have hfin : Module.finrank k A = (Module.finrank k A - 1) + 1 := by omega
        let eFin : Fin ((Module.finrank k A - 1) + 1) ≃ Fin (Module.finrank k A) :=
          finCongr hfin.symm
        rw [← Fintype.sum_equiv eFin (fun m ↦ c (eFin m) • v (eFin m))
          (fun k' ↦ c k' • v k') (fun _ ↦ rfl)]
        rw [Fin.sum_univ_succ]
        congr 1
      rw [hsucc] at hc
      simpa [v] using hc
    have hc0 : c 0 = 0 := by
      have := congrArg h hsplit
      rw [map_add, map_smul, map_sum, hv0, smul_eq_mul, mul_one, map_zero] at this
      have hsum0 : ∑ j : Fin (Module.finrank k A - 1),
          h (c ⟨(j : ℕ) + 1, by omega⟩ • (bK j : A)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [map_smul, (bK j).2, smul_zero]
      rw [hsum0, add_zero] at this
      exact this
    rw [hc0, zero_smul, zero_add] at hsplit
    have hkerSum : ∑ j : Fin (Module.finrank k A - 1),
        c ⟨(j : ℕ) + 1, by omega⟩ • bK j = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_sum, Submodule.coe_smul] using hsplit
    have hcb := (Fintype.linearIndependent_iff.mp bK.linearIndependent) _ hkerSum
    by_cases hi0 : i = 0
    · simpa [hi0] using hc0
    · have hi_nat : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0)
      have := hcb ⟨(i : ℕ) - 1, by omega⟩
      simpa [Fin.ext_iff, show ((i : ℕ) - 1 + 1) = (i : ℕ) by omega] using this
  have htop : ⊤ ≤ Submodule.span k (Set.range v) :=
    le_of_eq (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hli).trans (Fintype.card_fin _))).symm
  let b := Module.Basis.mk hli htop
  refine ⟨b, ?_, ?_⟩
  · simpa [b] using hv0
  · intro i hi
    simpa [b] using hvi i hi

/-- Corollary `\ref{fgdef-cor}`: Classification of `fgMul f g` on a finite-dimensional space
with `2 ≤ finrank k A` in explicit basis coordinates. -/
theorem fgMul_basis_cases [FiniteDimensional k A] (hdim : 2 ≤ Module.finrank k A)
    (q : k) (f g : A →ₗ[k] k) :
    (f = 0 → g ≠ 0 → ∃ e : Module.Basis (Fin (Module.finrank k A)) k A,
      (∀ i, fgMul f g (e ⟨0, by omega⟩) (e i) = e i) ∧
      (∀ j i, j ≠ ⟨0, by omega⟩ → fgMul f g (e j) (e i) = 0)) ∧
    (f ≠ 0 → (q - 1) • f + g = 0 →
      ∃ e : Module.Basis (Fin (Module.finrank k A)) k A,
        fgMul f g (e ⟨0, by omega⟩) (e ⟨0, by omega⟩) = (2 - q) • e ⟨0, by omega⟩ ∧
        (∀ i, i ≠ ⟨0, by omega⟩ →
          fgMul f g (e ⟨0, by omega⟩) (e i) = (1 - q) • e i) ∧
        (∀ i, i ≠ ⟨0, by omega⟩ → fgMul f g (e i) (e ⟨0, by omega⟩) = e i) ∧
        (∀ i j, i ≠ ⟨0, by omega⟩ → j ≠ ⟨0, by omega⟩ → fgMul f g (e i) (e j) = 0)) ∧
    (f = 0 → g = 0 → fgMul f g = 0) := by
  have : NeZero (Module.finrank k A) := ⟨by omega⟩
  have h0 : (⟨0, by omega⟩ : Fin (Module.finrank k A)) = 0 := Fin.ext rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl hg
    obtain ⟨e, he0, hei⟩ := exists_dual_basis_of_ne_zero hg
    refine ⟨e, fun i ↦ ?_, fun j i hj ↦ ?_⟩
    · simp [h0, fgMul_apply, he0]
    · rw [h0] at hj
      simp [fgMul_apply, hei j hj]
  · intro hf hfg
    obtain ⟨e, he0, hei⟩ := exists_dual_basis_of_ne_zero hf
    have hg_eq : ∀ x : A, g x = (1 - q) * f x := fun x ↦ by
      have hx := LinearMap.congr_fun hfg x
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply] at hx
      calc
        g x = -((q - 1) * f x) := eq_neg_of_add_eq_zero_right hx
        _ = (1 - q) * f x := by ring
    refine ⟨e, ?_, ?_, ?_, ?_⟩
    · rw [h0]
      simp only [fgMul_apply, he0, hg_eq, mul_one, one_smul]
      module
    · intro i hi
      rw [h0] at hi ⊢
      simp [fgMul_apply, hei i hi, he0, hg_eq]
    · intro i hi
      rw [h0] at hi ⊢
      simp [fgMul_apply, hei i hi, he0, hg_eq]
    · intro i j hi hj
      rw [h0] at hi hj
      simp [fgMul_apply, hei i hi, hei j hj, hg_eq]
  · rintro rfl rfl
    ext a b
    simp [fgMul_apply]

end RankOneConstructions

section ExplicitConstructions

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Proposition (Section 2.1, `\cite[Example 5]{Ka}`): multiplication `a ∘ b := a * φ b` induced
by a $\frac{1}{q}$-derivation `φ` on a commutative associative algebra `A`. -/
def qInvDerivationMul {k A : Type*} [CommRing k] [NonUnitalCommRing A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] (φ : A →ₗ[k] A) :
    A →ₗ[k] A →ₗ[k] A where
  toFun a := LinearMap.mulLeft k a ∘ₗ φ
  map_add' a₁ a₂ := by
    ext b
    simp [add_mul]
  map_smul' r a := by
    ext b
    simp [smul_mul_assoc]

/-- Evaluation formula for `qInvDerivationMul`. -/
@[simp] theorem qInvDerivationMul_apply {k A : Type*} [CommRing k] [NonUnitalCommRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (φ : A →ₗ[k] A) (a b : A) :
    qInvDerivationMul φ a b = a * φ b := by
  unfold qInvDerivationMul
  rfl

/-- Proposition (`\cite[Example 5]{Ka}`): for `q ≠ 0` and a $\frac{1}{q}$-derivation `φ`
(`NonAssocRing.IsDeltaDerivation q⁻¹ φ`), `(A, qInvDerivationMul φ)` is a $q$-pre-Lie
algebra. -/
theorem isQPreLie_qInvDerivationMul {k A : Type*} [Field k] [NonUnitalCommRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    {q : k} (hq : q ≠ 0) {φ : A →ₗ[k] A}
    (hφ : NonAssocRing.IsDeltaDerivation q⁻¹ φ) :
    IsQPreLie q (qInvDerivationMul φ) := by
  have hmul : ∀ x y : A, q • φ (x * y) = φ x * y + x * φ y := fun x y ↦ by
    rw [hφ.map_mul, smul_smul, mul_inv_cancel₀ hq, one_smul]
  rw [isQPreLie_iff]
  refine ⟨hq, ?_, ?_⟩
  · intro a b c
    simp only [qInvDerivationMul_apply, commBracket_apply]
    rw [smul_sub, ← mul_smul_comm q a (φ _), hmul b (φ c), ← mul_smul_comm q b (φ _),
      hmul a (φ c), mul_add, mul_add]
    have h1 : a * (b * φ (φ c)) = b * (a * φ (φ c)) := by
      rw [← mul_assoc, mul_comm a b, mul_assoc]
    have h2 : a * (φ b * φ c) - b * (φ a * φ c) =
        (a * φ b - b * φ a) * φ c := by
      rw [sub_mul, mul_assoc, mul_assoc]
    calc
      a * (φ b * φ c) + a * (b * φ (φ c)) - (b * (φ a * φ c) + b * (a * φ (φ c))) =
          (a * (φ b * φ c) - b * (φ a * φ c)) +
            (a * (b * φ (φ c)) - b * (a * φ (φ c))) := by abel
      _ = (a * φ b - b * φ a) * φ c := by rw [h2, h1, sub_self, add_zero]
  · intro a b c
    simp only [qInvDerivationMul_apply, commBracket_apply]
    have hcyc :
        ((a * φ b - b * φ a) * φ c + (b * φ c - c * φ b) * φ a +
          (c * φ a - a * φ c) * φ b) = 0 := by
      simp only [sub_mul, mul_assoc]
      rw [mul_comm (φ b) (φ c), mul_comm (φ a) (φ c), mul_comm (φ a) (φ b)]
      abel
    rw [hcyc, smul_zero]

/-- Multiplication `a ∘ b := B a b • s + q • B a s • b` defined from a symmetric bilinear form
`B`, a fixed vector `s`, and a scalar `q`. -/
def symmFormMul {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    (q : k) (B : LinearMap.BilinForm k A) (s : A) : A →ₗ[k] A →ₗ[k] A where
  toFun a := (B a).smulRight s + (q * B a s) • LinearMap.id
  map_add' a₁ a₂ := by
    ext b
    simp [add_smul, mul_add]
    abel
  map_smul' r a := by
    ext b
    simp [smul_smul, mul_left_comm]

/-- Evaluation formula for `symmFormMul`. -/
@[simp] theorem symmFormMul_apply {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    (q : k) (B : LinearMap.BilinForm k A) (s a b : A) :
    symmFormMul q B s a b = B a b • s + (q * B a s) • b := by
  unfold symmFormMul
  rfl

/-- Proposition (Section 2.1): For any symmetric bilinear form `B` on `A`, fixed `s : A`,
and `q ≠ 0`, `(A, symmFormMul q B s)` is a $q$-pre-Lie algebra. -/
theorem isQPreLie_symmFormMul {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    (q : k) (hq : q ≠ 0) {B : LinearMap.BilinForm k A} (hB : B.IsSymm) (s : A) :
    IsQPreLie q (symmFormMul q B s) := by
  have hsymm : ∀ x y : A, B x y = B y x := fun x y ↦ hB.eq x y
  rw [isQPreLie_iff]
  refine ⟨hq, ?_, ?_⟩
  · intro a b c
    simp only [symmFormMul_apply, commBracket_apply, map_add, map_sub, map_smul,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_add, smul_sub,
      smul_smul]
    rw [hsymm b a]
    module
  · intro a b c
    simp only [symmFormMul_apply, commBracket_apply, map_add, map_sub, map_smul,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
    rw [hsymm b a, hsymm c b, hsymm a c]
    module

/-- Proposition `\ref{daozi}` (element parameter `lam : A`): multiplication
`a ∘ b := a * P b + (1 - q) • (P a * b) + lam * a * b` from a derivation `P` on a commutative
associative algebra `A`. -/
def derivationEltMul {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (q : k) (lam : A) (P : Derivation k A A) : A →ₗ[k] A →ₗ[k] A where
  toFun a :=
    LinearMap.mulLeft k a ∘ₗ P.toLinearMap +
      (1 - q) • LinearMap.mulLeft k (P a) +
      LinearMap.mulLeft k (lam * a)
  map_add' a₁ a₂ := by
    ext b
    simp [add_mul, mul_add, smul_add, mul_assoc]
    abel
  map_smul' r a := by
    ext b
    simp only [RingHom.id_apply, LinearMap.add_apply, LinearMap.comp_apply,
      Derivation.coeFn_coe, LinearMap.mulLeft_apply, LinearMap.smul_apply,
      Derivation.map_smul, smul_mul_assoc, mul_smul_comm]
    rw [smul_comm (1 - q) r]
    simp [smul_add]

/-- Evaluation formula for `derivationEltMul`. -/
@[simp] theorem derivationEltMul_apply {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (q : k) (lam : A) (P : Derivation k A A) (a b : A) :
    derivationEltMul q lam P a b = a * P b + (1 - q) • (P a * b) + lam * a * b := by
  unfold derivationEltMul
  rfl

/-- Proposition `\ref{daozi}` (scalar parameter `lam : k`): multiplication
`a ∘ b := a * P b + (1 - q) • (P a * b) + lam • (a * b)`. -/
def derivationScalarMul {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (q lam : k) (P : Derivation k A A) : A →ₗ[k] A →ₗ[k] A :=
  derivationEltMul q (algebraMap k A lam) P

/-- Evaluation formula for `derivationScalarMul`. -/
@[simp] theorem derivationScalarMul_apply {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (q lam : k) (P : Derivation k A A) (a b : A) :
    derivationScalarMul q lam P a b = a * P b + (1 - q) • (P a * b) + lam • (a * b) := by
  simp [derivationScalarMul, Algebra.smul_def, mul_assoc]

/-- Proposition `\ref{daozi}` (`lam ∈ A`): for any derivation `P` on a commutative associative
algebra `A`, `lam : A`, and `q ≠ 0`, `(A, derivationEltMul q lam P)` is a $q$-pre-Lie
algebra. -/
theorem isQPreLie_derivationEltMul {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (q : k) (hq : q ≠ 0) (lam : A) (P : Derivation k A A) :
    IsQPreLie q (derivationEltMul q lam P) := by
  have hbr : ∀ x y : A,
      commBracket (derivationEltMul q lam P) x y = q • (x * P y - P x * y) := fun x y ↦ by
    simp only [commBracket_apply, derivationEltMul_apply]
    rw [show (1 - q) • (P x * y) = P x * y - q • (P x * y) by module]
    rw [show (1 - q) • (P y * x) = P y * x - q • (P y * x) by module]
    rw [mul_comm (P y) x, mul_comm x (P y), mul_comm y (P x), mul_assoc lam x y,
      mul_assoc lam y x, mul_comm y x]
    module
  rw [isQPreLie_iff]
  refine ⟨hq, ?_, ?_⟩
  · intro a b c
    rw [hbr a b]
    simp only [derivationEltMul_apply, Derivation.map_add, Derivation.map_sub,
      Derivation.map_smul, P.leibniz, smul_eq_mul]
    simp only [Algebra.smul_def, map_sub, map_one]
    ring
  · intro a b c
    rw [hbr a b, hbr b c, hbr c a]
    simp only [derivationEltMul_apply, Derivation.map_sub, Derivation.map_smul, P.leibniz,
      smul_eq_mul]
    simp only [Algebra.smul_def, map_sub, map_one]
    ring

/-- Proposition `\ref{daozi}` (`lam ∈ k`): specialization of `isQPreLie_derivationEltMul` to
scalar `lam : k` (`q ≠ 0`). -/
theorem isQPreLie_derivationScalarMul {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (q : k) (hq : q ≠ 0) (lam : k) (P : Derivation k A A) :
    IsQPreLie q (derivationScalarMul q lam P) :=
  isQPreLie_derivationEltMul q hq (algebraMap k A lam) P

/-- The canonical half-bracket multiplication `a ∘ b := (2 : k)⁻¹ • ⁅a, b⁆` on any Lie algebra
over a field `k` with `(2 : k) ≠ 0`, giving the trivial compatible $2$-pre-Lie algebra structure
(Remark 2.2(5), lines 384–388). -/
def halfBracketMul {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] :
    L →ₗ[k] L →ₗ[k] L :=
  (2 : k)⁻¹ • (LieAlgebra.ad k L).toLinearMap

/-- Evaluation formula for `halfBracketMul`. -/
@[simp] theorem halfBracketMul_apply {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (a b : L) :
    halfBracketMul (k := k) a b = (2 : k)⁻¹ • ⁅a, b⁆ := by
  unfold halfBracketMul
  rfl

/-- Remark 2.2(5) (`\label{trivial}`, lines 384–388): for any field `k` with `(2 : k) ≠ 0` and any
Lie algebra `L` over `k`, `(L, halfBracketMul)` is a compatible $2$-pre-Lie algebra structure
on `L`. -/
theorem isCompatibleQPreLie_two_halfBracketMul {k L : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    [LieRing L] [LieAlgebra k L] :
    IsCompatibleQPreLie (2 : k) (halfBracketMul (k := k) (L := L)) := by
  have hcomm : ∀ x y : L, commBracket (halfBracketMul (k := k) (L := L)) x y = ⁅x, y⁆ := by
    intro x y
    rw [commBracket_apply, halfBracketMul_apply, halfBracketMul_apply, ← lie_skew y x,
      smul_neg, sub_neg_eq_add, ← two_smul k, smul_smul, mul_inv_cancel₀ h2, one_smul]
  rw [isCompatibleQPreLie_def]
  refine ⟨?_, hcomm⟩
  rw [isQPreLie_iff]
  refine ⟨h2, ?_, ?_⟩
  · intro a b c
    rw [hcomm a b]
    simp only [halfBracketMul_apply, lie_smul, ← smul_sub, smul_smul]
    rw [show (2 : k) * ((2 : k)⁻¹ * (2 : k)⁻¹) = (2 : k)⁻¹ by
      field_simp [h2]]
    rw [lie_lie]
  · intro a b c
    rw [hcomm a b, hcomm b c, hcomm c a]
    simp only [halfBracketMul_apply, ← smul_add, show (2 : k) - 1 = 1 by ring, one_smul]
    rw [← lie_skew ⁅a, b⁆ c, ← lie_skew ⁅b, c⁆ a, ← lie_skew ⁅c, a⁆ b]
    have hjac := lie_jacobi c a b
    rw [show -⁅c, ⁅a, b⁆⁆ + -⁅a, ⁅b, c⁆⁆ + -⁅b, ⁅c, a⁆⁆ =
        -(⁅c, ⁅a, b⁆⁆ + ⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅c, a⁆⁆) by abel, hjac, neg_zero, smul_zero]

end ExplicitConstructions

end Papers.arxiv_2607_08389
