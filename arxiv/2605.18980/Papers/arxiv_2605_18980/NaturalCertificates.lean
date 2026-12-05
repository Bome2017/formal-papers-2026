module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Abel Castellanos-Joo, Deepak Kapur,
   "Computing Certificates in Archimedean Univariate Saturated Quadratic Modules",
   arXiv:2605.18980 (v1), https://arxiv.org/abs/2605.18980. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.QuadraticModule.Basic
public import PaperLib.FieldTheory.IsRealClosed.Basic
public import PaperLib.Optimization.SumOfSquares.UnivariateBasicLemma
public import Papers.arxiv_2605_18980.Defs
public import Papers.arxiv_2605_18980.QuadraticFactors
public import Papers.arxiv_2605_18980.RaiseMultiplicity

import PaperLib.FieldTheory.IsRealClosed.Polynomial
import Papers.arxiv_2605_18980.Compactification
import Papers.arxiv_2605_18980.NaturalProducts
import Papers.arxiv_2605_18980.RedundantIntervals
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Algebra.Polynomial.Eval.OneSided
import TauCeti.Algebra.Polynomial.RealClosed.Sign
import TauCeti.FieldTheory.RealClosure.IVT

/-!
# Certificates of Natural Generators, Empty-Locus Certificate, and Marshall Theorem 3.2

Formalization of Sections 2.6, 3, and 4.5 of `arXiv:2605.18980v1`:

1. **Linear natural-generator certificates** (Section 4.5.1, `main.tex:1593-1611`):
   - `left_linear_naturalGenerator_mem` (`X - C (a 0) ∈ QM(G)`),
   - `right_linear_naturalGenerator_mem` (`-(X - C (b (Fin.last m))) ∈ QM(G)`).
2. **Quadratic natural-generator certificates** (Section 4.5.2, `main.tex:1613-1681`):
   - `gap_quadratic_naturalGenerator_mem` (`(X - C (b i)) * (X - C (a (i + 1))) ∈ QM(G)`),
     covering the direct simple-root case, boundary cases `c₁ = a_{i+1}` and `c₂ = b_i`
     (including higher odd multiplicities), crossed roots `c₂ < c₁`, and ordered roots
     `c₁ ≤ c₂` using the repaired lemmas in `QuadraticFactors` and `RaiseMultiplicity`.
3. **Empty-locus certificates** (Section 4.5.3, `main.tex:1683-1734`):
   - `empty_locus_exists_eps` over arbitrary ordered real closed fields (strictly separating
     `max_{x} min_{g ∈ G} g(x) < 0` across the partition cut out by differences `g - h`),
   - `neg_one_mem_quadraticModuleClosure_of_empty` (`-1 ∈ QM(G)` when `uniBasicClosedSet G = ∅`).
4. **Marshall (2005) Theorem 3.2 and end-to-end `algSaturatedCert`** (`sec:cert-elem-ponats-2`,
   `main.tex:606-617` and Section 4.5):
   - `marshall_isSaturated_iff_endpoint_derivative`,
   - `saturatedCert_mem` and `saturatedCert_exists_sum`.
-/

public section

namespace Papers.arxiv_2605_18980

open Polynomial Set

/-! ### Private Algebraic, Sign, and Interval-Restriction Helpers -/

section Helpers

private lemma qm_le_of_subset {R : Type*} [CommRing R] {G₁ G₂ : Set R}
    (h : G₁ ⊆ (AddSubmonoid.quadraticModuleClosure G₂ : Set R)) :
    AddSubmonoid.quadraticModuleClosure G₁ ≤ AddSubmonoid.quadraticModuleClosure G₂ :=
  (AddSubmonoid.quadraticModuleClosure_le_iff
    (AddSubmonoid.isQuadraticModule_quadraticModuleClosure G₂)).mpr h

private lemma isSumSq_C_of_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] {c : K} (hc : 0 ≤ c) : IsSumSq (C c : K[X]) := by
  obtain ⟨r, hr⟩ := IsSquare.of_nonneg hc
  exact (show C c = C r * C r by rw [← C_mul, ← hr]) ▸ IsSquare.isSumSq ⟨C r, rfl⟩

private lemma odd_pow_neg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (hn : Odd n) {x : K} (hx : x < 0) : x ^ n < 0 := by
  rw [show x = -(-x) by ring, hn.neg_pow, neg_lt_zero]
  exact pow_pos (neg_pos.mpr hx) n

private lemma eval_nonneg_of_pos_Ioo_left {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {p : K[X]} {l r : K} (hlr : l < r)
    (hp : ∀ x ∈ Set.Ioo l r, 0 ≤ p.eval x) : 0 ≤ p.eval r := by
  by_contra! hlt
  obtain ⟨l₀, _, hl₀r, _, hL, _⟩ := p.exists_derivSignLeft_derivSignRight r
  have hLr : p.derivSignLeft r = -1 := by
    rw [derivSignLeft_eq_sign_eval p hlt.ne, sign_neg hlt]
  obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt hlr hl₀r)
  have hneg : p.eval y < 0 :=
    sign_eq_neg_one_iff.mp ((hL y ⟨(le_max_right _ _).trans_lt hy1, hy2⟩).trans hLr)
  linarith [hp y ⟨(le_max_left _ _).trans_lt hy1, hy2⟩]

private lemma eval_nonneg_of_pos_Ioo_right {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {p : K[X]} {r u : K} (hru : r < u)
    (hp : ∀ x ∈ Set.Ioo r u, 0 ≤ p.eval x) : 0 ≤ p.eval r := by
  by_contra! hlt
  obtain ⟨_, u₀, _, hru₀, _, hR⟩ := p.exists_derivSignLeft_derivSignRight r
  have hRr : p.derivSignRight r = -1 := by
    rw [derivSignRight_eq_sign_eval p hlt.ne, sign_neg hlt]
  obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hru hru₀)
  have hneg : p.eval y < 0 :=
    sign_eq_neg_one_iff.mp ((hR y ⟨hy1, hy2.trans_le (min_le_right _ _)⟩).trans hRr)
  linarith [hp y ⟨hy1, hy2.trans_le (min_le_left _ _)⟩]

private lemma compNeg_X_sub_C {R : Type*} [CommRing R] (a : R) :
    compNeg (X - C a) = -(X - C (-a)) := by
  simp only [compNeg_def, sub_comp, X_comp, C_comp, map_neg]; ring

private lemma derivative_compNeg {R : Type*} [CommRing R] (g : R[X]) :
    (compNeg g).derivative = -compNeg (g.derivative) := by
  simp only [compNeg_def, derivative_comp, derivative_neg, derivative_X]; ring

private lemma interval_decomp_Iio_of_derivSignLeft_neg {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {f : K[X]} {a : K}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({f} : Set K[X]), |x| ≤ B)
    (hL : f.derivSignLeft a = -1) :
    uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Iio a = ∅ ∨
      ∃ (k : ℕ) (c d : Fin (k + 1) → K), IsOrderedIntervalFamily c d ∧ d (Fin.last k) < a ∧
        uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Iio a = unionIcc c d := by
  classical
  obtain ⟨l, _, hla, _, hfL, _⟩ := f.exists_derivSignLeft_derivSignRight a
  have hneg : ∀ x ∈ Set.Ioo l a, f.eval x < 0 := fun x hx ↦
    sign_eq_neg_one_iff.mp ((hfL x hx).trans hL)
  let G' : Set K[X] := {f, -(X - C l)}
  have hG' : G'.Finite := (Set.finite_singleton _).insert _
  have hS_eq : uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Iio a = uniBasicClosedSet G' := by
    ext x
    simp only [Set.mem_inter_iff, mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq,
      Set.mem_Iio, G', Set.mem_insert_iff, forall_eq_or_imp, eval_neg, eval_sub, eval_X, eval_C,
      neg_nonneg, sub_nonpos]
    refine ⟨fun ⟨hfx, hxa⟩ ↦ ⟨hfx, not_lt.mp fun hlx ↦ (hneg x ⟨hlx, hxa⟩).not_ge hfx⟩,
      fun ⟨hfx, hxl⟩ ↦ ⟨hfx, hxl.trans_lt hla⟩⟩
  obtain ⟨B, hB⟩ := hbd
  have hbd' : ∃ B' : K, ∀ x ∈ uniBasicClosedSet G', |x| ≤ B' :=
    ⟨B, fun x hx ↦ hB x (hS_eq ▸ hx).1⟩
  obtain ⟨n, c, d, ho, heq⟩ := exists_orderedIntervalFamily_uniBasicClosedSet hG' hbd'
  cases n with
  | zero => exact Or.inl (by rw [hS_eq, heq, unionIcc_zero])
  | succ k =>
    have hdm_mem : d (Fin.last k) ∈ uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Iio a := by
      rw [hS_eq, heq, mem_unionIcc_iff]
      exact ⟨Fin.last k, (isOrderedIntervalFamily_iff.mp ho).1 _, le_rfl⟩
    exact Or.inr ⟨k, c, d, ho, hdm_mem.2, hS_eq.trans heq⟩

private lemma compNeg_orderedIntervalFamily {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {G : Finset K[X]} {m : ℕ} {a b : Fin (m + 1) → K}
    (ho : IsOrderedIntervalFamily a b)
    (hS : uniBasicClosedSet (G : Set K[X]) = unionIcc a b) :
    let G' := G.image compNeg
    let a' : Fin (m + 1) → K := fun i ↦ -b i.rev
    let b' : Fin (m + 1) → K := fun i ↦ -a i.rev
    IsOrderedIntervalFamily a' b' ∧ uniBasicClosedSet (G' : Set K[X]) = unionIcc a' b' := by
  intro G' a' b'
  refine ⟨isOrderedIntervalFamily_iff.mpr
    ⟨fun i ↦ neg_le_neg ((isOrderedIntervalFamily_iff.mp ho).1 i.rev),
     fun i j hij ↦ neg_lt_neg ((isOrderedIntervalFamily_iff.mp ho).2 j.rev i.rev
       (Fin.rev_lt_rev.mpr hij))⟩, ?_⟩
  ext x
  have hx_mem : x ∈ uniBasicClosedSet (G' : Set K[X]) ↔
      -x ∈ uniBasicClosedSet (G : Set K[X]) := by
    simp only [mem_uniBasicClosedSet_iff, Finset.mem_coe, G', Finset.mem_image]
    exact ⟨fun h g hg ↦ by simpa [eval_compNeg] using h (compNeg g) ⟨g, hg, rfl⟩,
      fun h g' hg' ↦ by rcases hg' with ⟨g, hg, rfl⟩; simpa [eval_compNeg] using h g hg⟩
  rw [hx_mem, hS, mem_unionIcc_iff, mem_unionIcc_iff]
  exact ⟨fun ⟨i, h1, h2⟩ ↦ ⟨i.rev, by dsimp [a']; rw [Fin.rev_rev]; linarith,
      by dsimp [b']; rw [Fin.rev_rev]; linarith⟩,
    fun ⟨i, h1, h2⟩ ↦ ⟨i.rev, by dsimp [b'] at h2; linarith, by dsimp [a'] at h1; linarith⟩⟩

private lemma compNeg_image_compNeg {K : Type*} [CommRing K] [DecidableEq K[X]]
    (G : Finset K[X]) :
    compNeg '' ((G.image compNeg : Finset K[X]) : Set K[X]) = (G : Set K[X]) := by
  ext p
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
  exact ⟨fun hp ↦ by
      rcases hp with ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      simpa [compNeg_compNeg] using hq,
    fun hp ↦ ⟨compNeg p, ⟨p, hp, rfl⟩, compNeg_compNeg p⟩⟩

end Helpers

/-! ### Part 1: Linear Natural Generators (Section 4.5.1) -/

section LinearNaturalGenerators

/-- **Section 4.5.1 (left linear generator)** (`main.tex:1593-1611`): if
`S = uniBasicClosedSet (G : Set K[X]) = unionIcc a b` is bounded and nonempty (`m + 1` intervals),
and `∃ g ∈ G, g.eval (a 0) = 0 ∧ 0 < g.derivative.eval (a 0)`, then `X - C (a 0) ∈ QM(G)`. -/
theorem left_linear_naturalGenerator_mem {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    {m : ℕ} {a b : Fin (m + 1) → K} (ho : IsOrderedIntervalFamily a b)
    (hS : uniBasicClosedSet (G : Set K[X]) = unionIcc a b)
    (hg : ∃ g ∈ G, g.eval (a 0) = 0 ∧ 0 < g.derivative.eval (a 0)) :
    X - C (a 0) ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) := by
  obtain ⟨g, hgG, hga0, hg'a0⟩ := hg
  obtain ⟨hg0, hg_rm, hgR, hgL, _⟩ := simple_root_of_derivative_pos hga0 hg'a0
  have ha0_mem : a 0 ∈ uniBasicClosedSet (G : Set K[X]) :=
    hS ▸ mem_unionIcc_iff.mpr ⟨0, le_rfl, (isOrderedIntervalFamily_iff.mp ho).1 0⟩
  have hg_qm : g ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) :=
    AddSubmonoid.subset_quadraticModuleClosure _ hgG
  obtain ⟨h, hgh_qm, hbd_gh, _, _, hcop_gh, hh_pos, hpres⟩ :=
    compactify_mem_quadraticModuleClosure hbd hg0 hg_qm
  let f : K[X] := g * h
  have hf0 : f ≠ 0 := mul_ne_zero hg0 fun h0 ↦ by
    have hp := hh_pos (a 0) ha0_mem; simp [h0] at hp
  obtain ⟨hf_rm, hf_L, hf_R⟩ := hpres (a 0) ha0_mem
  have hGa : uniBasicClosedSet (G : Set K[X]) ⊆ Set.Ici (a 0) := fun x hx ↦ by
    rw [hS] at hx
    exact (isLeftEndpoint_iff_forall_le.mp ((isLeftEndpoint_unionIcc_iff ho).mpr rfl)).2 x hx
  have hInt := interval_decomp_Iio_of_derivSignLeft_neg hbd_gh (hf_L.trans hgL)
  obtain ⟨hp'_qm, hp'_neg, _, _, hp'_ne, hp'_rm, _, hp'_R, _⟩ :=
    algRemoveStrictPosLeft_spec hbd hf0 hgh_qm hGa hInt
  set res := algRemoveStrictPosLeft f (a 0)
  set p' := f + res.2 * res.1
  have hp'_rm_eq : p'.rootMultiplicity (a 0) = 1 := hp'_rm.trans (hf_rm.trans hg_rm)
  have hp'_R_eq : p'.derivSignRight (a 0) = 1 := hp'_R.trans (hf_R.trans hgR)
  have hp'_dvd : X - C (a 0) ∣ p' :=
    dvd_iff_isRoot.mpr (by rw [IsRoot.def]; exact (rootMultiplicity_pos hp'_ne).mp (by omega))
  let t₁ : K[X] := X - C (a 0)
  let t₂ : K[X] := p' /ₘ (X - C (a 0))
  have hp'_fac : p' = t₁ * t₂ := by
    have hdiv := modByMonic_add_div p' (X - C (a 0))
    rw [(modByMonic_eq_zero_iff_dvd (monic_X_sub_C (a 0))).mpr hp'_dvd, zero_add] at hdiv
    exact hdiv.symm
  have ht₂_ne : t₂.eval (a 0) ≠ 0 := fun h0 ↦ by
    obtain ⟨q₀, hq₀⟩ := dvd_iff_isRoot.mpr h0
    have hle := (le_rootMultiplicity_iff hp'_ne).mpr
      (⟨q₀, by rw [hp'_fac, hq₀]; dsimp [t₁]; ring⟩ : (X - C (a 0)) ^ 2 ∣ p')
    omega
  have hcop : IsCoprime t₁ t₂ := isCoprime_X_sub_C_left_iff.mpr ht₂_ne
  have hp'_ge : ∀ x ∈ uniBasicClosedSet ({p'} : Set K[X]), a 0 ≤ x := fun x hx ↦
    by_contra fun hlt ↦ (hp'_neg x (not_le.mp hlt)).not_ge (hx p' (Set.mem_singleton p'))
  have ht₁_pos : t₁ ∈ posSet (uniBasicClosedSet ({p'} : Set K[X])) := by
    rw [mem_posSet_iff]; intro x hx
    simp only [t₁, eval_sub, eval_X, eval_C, sub_nonneg]; exact hp'_ge x hx
  have ht₂_pos : t₂ ∈ posSet (uniBasicClosedSet ({p'} : Set K[X])) := by
    rw [mem_posSet_iff]; intro x hx
    rcases (hp'_ge x hx).eq_or_lt with heq | hlt
    · rw [← heq]
      obtain ⟨_, u, _, hau, _, hp'R⟩ := p'.exists_derivSignLeft_derivSignRight (a 0)
      refine eval_nonneg_of_pos_Ioo_right hau fun y hy ↦ ?_
      have hpy : 0 < p'.eval y := sign_eq_one_iff.mp ((hp'R y hy).trans hp'_R_eq)
      have ht1y : 0 < t₁.eval y := by simp only [t₁, eval_sub, eval_X, eval_C]; linarith [hy.1]
      rw [hp'_fac, eval_mul] at hpy
      exact (mul_nonneg_iff_of_pos_left ht1y).mp hpy.le
    · have hp'x := hx p' (Set.mem_singleton p')
      have ht1x : 0 < t₁.eval x := by simp only [t₁, eval_sub, eval_X, eval_C]; linarith
      rw [hp'_fac, eval_mul] at hp'x
      exact (mul_nonneg_iff_of_pos_left ht1x).mp hp'x
  exact factor_mem_quadraticModuleClosure hbd hp'_fac hp'_ne hp'_qm hcop ht₁_pos ht₂_pos

/-- **Section 4.5.1 (right linear generator)** (`main.tex:1610-1611`): symmetric counterpart of
`left_linear_naturalGenerator_mem` via `compNeg` (`X ↦ -X`), proving `-(X - C (b (Fin.last m))) ∈
QM(G)`. -/
theorem right_linear_naturalGenerator_mem {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    {m : ℕ} {a b : Fin (m + 1) → K} (ho : IsOrderedIntervalFamily a b)
    (hS : uniBasicClosedSet (G : Set K[X]) = unionIcc a b)
    (hg : ∃ g ∈ G, g.eval (b (Fin.last m)) = 0 ∧ g.derivative.eval (b (Fin.last m)) < 0) :
    -(X - C (b (Fin.last m))) ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) := by
  classical
  let G' : Finset K[X] := G.image compNeg
  let a' : Fin (m + 1) → K := fun i ↦ -b i.rev
  let b' : Fin (m + 1) → K := fun i ↦ -a i.rev
  obtain ⟨ho', hS'⟩ := compNeg_orderedIntervalFamily ho hS
  obtain ⟨B, hB⟩ := hbd
  have hbd' : ∃ B' : K, ∀ x ∈ uniBasicClosedSet (G' : Set K[X]), |x| ≤ B' :=
    ⟨B, fun x hx ↦ by
      have hx_neg : -x ∈ uniBasicClosedSet (G : Set K[X]) := fun p hp ↦ by
        have h := hx (compNeg p) (Finset.mem_image_of_mem compNeg hp)
        simpa [eval_compNeg] using h
      simpa [abs_neg] using hB (-x) hx_neg⟩
  obtain ⟨g, hgG, hgb, hg'b⟩ := hg
  have ha0' : a' 0 = -b (Fin.last m) := by dsimp [a']; rw [Fin.rev_zero]
  have hg' : ∃ g' ∈ G', g'.eval (a' 0) = 0 ∧ 0 < g'.derivative.eval (a' 0) := by
    refine ⟨compNeg g, Finset.mem_image_of_mem compNeg hgG, ?_, ?_⟩
    · rw [ha0', eval_compNeg, neg_neg, hgb]
    · rw [ha0', derivative_compNeg, eval_neg, eval_compNeg, neg_neg, neg_pos]; exact hg'b
  have hmem' := left_linear_naturalGenerator_mem hbd' ho' hS' hg'
  have him := compNeg_mem_quadraticModuleClosure_image hmem'
  rw [Fin.rev_zero, compNeg_image_compNeg G, compNeg_X_sub_C, neg_neg] at him
  exact him

end LinearNaturalGenerators

/-! ### Part 2: Quadratic Natural Generators (Section 4.5.2) -/

section QuadraticNaturalGenerators

private lemma root_mem_interval_right_of_neg {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {g : K[X]} (hg0 : g ≠ 0) {b_i a₁ u : K}
    (hba : b_i < a₁) (hbu : b_i < u) (hneg : ∀ x ∈ Set.Ioo b_i u, g.eval x < 0)
    (ha₁_nn : 0 ≤ g.eval a₁) :
    ∃ c₁ : K, b_i < c₁ ∧ c₁ ≤ a₁ ∧ g.eval c₁ = 0 ∧ ∀ x ∈ Set.Ioo b_i c₁, g.eval x < 0 := by
  classical
  have hne : ∃ r ∈ Set.Ioo b_i a₁ ∪ {a₁}, g.eval r = 0 := by
    rcases ha₁_nn.eq_or_lt with h0 | hpos
    · exact ⟨a₁, Or.inr rfl, h0.symm⟩
    · obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hba hbu)
      obtain ⟨r, hr, hr0⟩ := g.exists_root_Ioo_of_mul_neg (hy2.trans_le (min_le_left _ _))
        (mul_neg_of_neg_of_pos (hneg y ⟨hy1, hy2.trans_le (min_le_right _ _)⟩) hpos)
      exact ⟨r, Or.inl ⟨hy1.trans hr.1, hr.2⟩, hr0⟩
  let R : Finset K := g.roots.toFinset.filter fun r ↦ b_i < r ∧ r ≤ a₁
  have hR : R.Nonempty := by
    obtain ⟨r, hr_mem, hr0⟩ := hne
    refine ⟨r, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hg0).mpr hr0), ?_⟩⟩
    rcases hr_mem with h | rfl
    · exact ⟨h.1, h.2.le⟩
    · exact ⟨hba, le_rfl⟩
  let c₁ : K := R.min' hR
  have hc₁_mem := Finset.mem_filter.mp (R.min'_mem hR)
  have hc₁_root : g.eval c₁ = 0 := (mem_roots hg0).mp (Multiset.mem_toFinset.mp hc₁_mem.1)
  refine ⟨c₁, hc₁_mem.2.1, hc₁_mem.2.2, hc₁_root, fun x hx ↦ ?_⟩
  obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hx.1 (lt_min hbu hc₁_mem.2.1))
  have hy_neg : g.eval y < 0 :=
    hneg y ⟨hy1, hy2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hyx : y ≤ x := (hy2.trans_le (min_le_left _ _)).le
  have hno : ∀ z ∈ Set.Icc y x, g.eval z ≠ 0 := fun z hz hz0 ↦ by
    have hzx : z < c₁ := hz.2.trans_lt hx.2
    have hbz : b_i < z := hy1.trans_le hz.1
    have hzR : z ∈ R := Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((mem_roots hg0).mpr hz0), hbz, hzx.le.trans hc₁_mem.2.2⟩
    exact hzx.not_ge (R.min'_le z hzR)
  have hmul := g.eval_mul_pos_of_no_roots hyx hno
  exact neg_of_mul_pos_right hmul hy_neg.le

private lemma locate_gap_in_intervalFamily {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {k : ℕ} {c d : Fin (k + 1) → K} (ho : IsOrderedIntervalFamily c d)
    {f : K[X]} (hSf : uniBasicClosedSet ({f} : Set K[X]) = unionIcc c d)
    {b_i c₁ : K} (hbc : b_i < c₁)
    (hb_mem : b_i ∈ uniBasicClosedSet ({f} : Set K[X]))
    (hc₁_mem : c₁ ∈ uniBasicClosedSet ({f} : Set K[X]))
    (hneg : ∀ x ∈ Set.Ioo b_i c₁, f.eval x < 0) :
    ∃ (j : ℕ) (hj : j + 1 < k + 1), b_i = d ⟨j, by omega⟩ ∧ c₁ = c ⟨j + 1, hj⟩ := by
  have hno_Ioo : ∀ x ∈ Set.Ioo b_i c₁, x ∉ unionIcc c d := fun x hx hS ↦
    (hneg x hx).not_ge ((hSf ▸ hS) f (Set.mem_singleton f))
  obtain ⟨j, hcj, hjd⟩ := mem_unionIcc_iff.mp (hSf ▸ hb_mem)
  have hb_eq : b_i = d j := by
    refine le_antisymm hjd (le_of_not_gt fun hlt ↦ ?_)
    obtain ⟨x, hx1, hx2⟩ := exists_between (lt_min hlt hbc)
    exact hno_Ioo x ⟨hx1, hx2.trans_le (min_le_right _ _)⟩
      (mem_unionIcc_iff.mpr ⟨j, hcj.trans hx1.le, (hx2.trans_le (min_le_left _ _)).le⟩)
  obtain ⟨r, hcr, _⟩ := mem_unionIcc_iff.mp (hSf ▸ hc₁_mem)
  have hjr : j < r := by
    by_contra! hrj
    rcases eq_or_lt_of_le hrj with rfl | hlt
    · linarith
    · have := (isOrderedIntervalFamily_iff.mp ho).2 r j hlt
      have := (isOrderedIntervalFamily_iff.mp ho).1 j
      linarith
  have hj1_lt : (j : ℕ) + 1 < k + 1 := by omega
  let j1 : Fin (k + 1) := ⟨(j : ℕ) + 1, hj1_lt⟩
  have hr_eq : r = j1 := by
    refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) (Fin.mk_le_mk.mpr (by omega))
    have h1 : b_i < c j1 := hb_eq ▸ (isOrderedIntervalFamily_iff.mp ho).2 j j1
      (by simp [j1, Fin.lt_def])
    have h2 : c j1 < c₁ := ((isOrderedIntervalFamily_iff.mp ho).1 j1).trans_lt
      (((isOrderedIntervalFamily_iff.mp ho).2 j1 r hlt).trans_le hcr)
    exact hno_Ioo (c j1) ⟨h1, h2⟩
      (mem_unionIcc_iff.mpr ⟨j1, le_rfl, (isOrderedIntervalFamily_iff.mp ho).1 j1⟩)
  subst hr_eq
  have hc₁_eq : c₁ = c j1 := by
    refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) hcr
    have h1 : b_i < c j1 := hb_eq ▸ (isOrderedIntervalFamily_iff.mp ho).2 j j1
      (by simp [j1, Fin.lt_def])
    exact hno_Ioo (c j1) ⟨h1, hlt⟩
      (mem_unionIcc_iff.mpr ⟨j1, le_rfl, (isOrderedIntervalFamily_iff.mp ho).1 j1⟩)
  exact ⟨j.1, hj1_lt, hb_eq, hc₁_eq⟩

private lemma left_half_gap_factor_mem {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    {b_i a₁ : K} (hba : b_i < a₁) (hb_mem : b_i ∈ uniBasicClosedSet (G : Set K[X]))
    (ha_mem : a₁ ∈ uniBasicClosedSet (G : Set K[X]))
    {g₁ : K[X]} (hg₁ : g₁ ∈ G) (hg₁b : g₁.eval b_i = 0) (hg₁'b : g₁.derivative.eval b_i < 0) :
    ∃ (c₁ : K) (m₁ : ℕ), b_i < c₁ ∧ c₁ ≤ a₁ ∧ Odd m₁ ∧
      (X - C b_i) * (X - C c₁) ^ m₁ ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) := by
  classical
  obtain ⟨hg₁_ne, hg₁_rm, _, hg₁L, _, u, _, hbu, _, hg₁_neg⟩ :=
    simple_root_of_derivative_neg hg₁b hg₁'b
  obtain ⟨c₁, hbc₁, hc₁a₁, hc₁_root, hneg_Ioo⟩ :=
    root_mem_interval_right_of_neg hg₁_ne hba hbu hg₁_neg (ha_mem g₁ hg₁)
  obtain ⟨B₀, hB₀⟩ := hbd
  let B₁ : K := max B₀ (max |b_i| |a₁|)
  have hB₁ : ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B₁ :=
    fun x hx ↦ (hB₀ x hx).trans (le_max_left _ _)
  have hbc_Icc : ∀ r ∈ Set.Icc b_i a₁, r ∈ Set.Icc (-B₁) B₁ := fun r hr ↦ by
    have hbB : |b_i| ≤ B₁ := (le_max_left |b_i| |a₁|).trans (le_max_right _ _)
    have haB : |a₁| ≤ B₁ := (le_max_right |b_i| |a₁|).trans (le_max_right _ _)
    rw [Set.mem_Icc] at hr ⊢
    exact ⟨(neg_le_of_abs_le hbB).trans hr.1, hr.2.trans ((le_abs_self a₁).trans haB)⟩
  obtain ⟨h₁, hf₁_qm, hbd_f₁, _, _, _, hh₁_pos, hpres⟩ :=
    compactify_mem_quadraticModuleClosure_on_Icc hB₁ hg₁_ne
      (AddSubmonoid.subset_quadraticModuleClosure _ hg₁)
  let f₁ : K[X] := g₁ * h₁
  have hf₁_ne : f₁ ≠ 0 := mul_ne_zero hg₁_ne fun h0 ↦ by
    have := hh₁_pos b_i (hbc_Icc b_i ⟨le_rfl, hba.le⟩); simp [h0] at this
  obtain ⟨hf₁_rm_b, hf₁_L_b, _⟩ := hpres b_i (hbc_Icc b_i ⟨le_rfl, hba.le⟩)
  obtain ⟨hf₁_rm_c, _, _⟩ := hpres c₁ (hbc_Icc c₁ ⟨hbc₁.le, hc₁a₁⟩)
  have hf₁_neg : ∀ x ∈ Set.Ioo b_i c₁, f₁.eval x < 0 := fun x hx ↦ by
    have hhx := hh₁_pos x (hbc_Icc x ⟨hx.1.le, hx.2.le.trans hc₁a₁⟩)
    rw [eval_mul]
    exact mul_neg_of_neg_of_pos (hneg_Ioo x hx) hhx
  have hf₁_Lc₁ : f₁.derivSignLeft c₁ = -1 := by
    obtain ⟨l₀, _, hl₀c₁, _, hLf₁, _⟩ := f₁.exists_derivSignLeft_derivSignRight c₁
    obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt hbc₁ hl₀c₁)
    have hfy := hf₁_neg y ⟨(le_max_left _ _).trans_lt hy1, hy2⟩
    exact (hLf₁ y ⟨(le_max_right _ _).trans_lt hy1, hy2⟩).symm.trans (sign_neg hfy)
  let m₁ : ℕ := g₁.rootMultiplicity c₁
  rcases Nat.even_or_odd m₁ with hm₁_even | hm₁_odd
  · have hb_mem_f₁ : b_i ∈ uniBasicClosedSet ({f₁} : Set K[X]) := fun p hp ↦ by
      rcases Set.mem_singleton_iff.mp hp with rfl
      simp [f₁, eval_mul, hg₁b]
    have hc₁_mem_f₁ : c₁ ∈ uniBasicClosedSet ({f₁} : Set K[X]) := fun p hp ↦ by
      rcases Set.mem_singleton_iff.mp hp with rfl
      simp [f₁, eval_mul, hc₁_root]
    obtain ⟨k, c, d, ho₁, hSf₁⟩ := exists_orderedIntervalFamily_pos_of_nonempty
      (Set.finite_singleton f₁) hbd_f₁ ⟨b_i, hb_mem_f₁⟩
    obtain ⟨j, hj, hb_eq, hc₁_eq⟩ :=
      locate_gap_in_intervalFamily ho₁ hSf₁ hbc₁ hb_mem_f₁ hc₁_mem_f₁ hf₁_neg
    have hraise := raise_even_rootMultiplicity_mem_quadraticModuleClosure ho₁ hSf₁ hj
      (by rw [← hb_eq, hf₁_rm_b, hg₁_rm]) (by rw [← hc₁_eq, hf₁_rm_c])
      odd_one hm₁_even
    rw [← hb_eq, ← hc₁_eq, pow_one] at hraise
    refine ⟨c₁, m₁ + 1, hbc₁, hc₁a₁, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hm₁_even; exact ⟨t, by omega⟩
    · exact qm_le_of_subset (Set.singleton_subset_iff.mpr hf₁_qm) hraise
  · have hf₁_Rc₁ : f₁.derivSignRight c₁ = 1 := by
      have h := (derivSignLeft_eq_neg_derivSignRight_iff hf₁_ne c₁).mpr (hf₁_rm_c ▸ hm₁_odd)
      rw [hf₁_Lc₁] at h; simpa using (congrArg Neg.neg h).symm
    let t₁ : K[X] := (X - C b_i) * (X - C c₁) ^ m₁
    let t₂ : K[X] := f₁ /ₘ t₁
    have hcop_pow : IsCoprime (X - C b_i) ((X - C c₁) ^ m₁) := by
      refine IsCoprime.pow_right ?_
      rw [isCoprime_X_sub_C_left_iff]; simp [sub_ne_zero.mpr hbc₁.ne]
    have ht₁_dvd : t₁ ∣ f₁ := hcop_pow.mul_dvd
      (dvd_iff_isRoot.mpr (by
        rw [IsRoot.def]
        exact (rootMultiplicity_pos hf₁_ne).mp (by rw [hf₁_rm_b, hg₁_rm]; exact Nat.one_pos)))
      ((pow_dvd_pow (X - C c₁) hf₁_rm_c.symm.le).trans (pow_rootMultiplicity_dvd f₁ c₁))
    have ht₁_monic : t₁.Monic := (monic_X_sub_C b_i).mul ((monic_X_sub_C c₁).pow m₁)
    have hf₁_fac : f₁ = t₁ * t₂ := by
      have hdiv := modByMonic_add_div f₁ t₁
      rw [(modByMonic_eq_zero_iff_dvd ht₁_monic).mpr ht₁_dvd, zero_add] at hdiv
      exact hdiv.symm
    have ht₂_ne_b : t₂.eval b_i ≠ 0 := fun h0 ↦ by
      obtain ⟨q₀, hq₀⟩ := dvd_iff_isRoot.mpr h0
      have hle := (le_rootMultiplicity_iff hf₁_ne).mpr
        (⟨(X - C c₁) ^ m₁ * q₀, by rw [hf₁_fac, hq₀]; dsimp [t₁]; ring⟩ : (X - C b_i) ^ 2 ∣ f₁)
      rw [hf₁_rm_b, hg₁_rm] at hle; omega
    have ht₂_ne_c : t₂.eval c₁ ≠ 0 := fun h0 ↦ by
      obtain ⟨q₀, hq₀⟩ := dvd_iff_isRoot.mpr h0
      have hle := (le_rootMultiplicity_iff hf₁_ne).mpr
        (⟨(X - C b_i) * q₀, by
          rw [hf₁_fac, hq₀]; dsimp [t₁]; rw [pow_succ]; ring⟩ : (X - C c₁) ^ (m₁ + 1) ∣ f₁)
      rw [hf₁_rm_c] at hle; omega
    have hcop_t : IsCoprime t₁ t₂ := by
      refine IsCoprime.mul_left (isCoprime_X_sub_C_left_iff.mpr ht₂_ne_b) (IsCoprime.pow_left ?_)
      exact isCoprime_X_sub_C_left_iff.mpr ht₂_ne_c
    have hSf₁_gap : ∀ x ∈ uniBasicClosedSet ({f₁} : Set K[X]), x ≤ b_i ∨ c₁ ≤ x := fun x hx ↦
      by_contra fun hnot ↦ by
        rw [not_or, not_le, not_le] at hnot
        exact (hf₁_neg x hnot).not_ge (hx f₁ (Set.mem_singleton f₁))
    have ht₁_pos : t₁ ∈ posSet (uniBasicClosedSet ({f₁} : Set K[X])) := by
      rw [mem_posSet_iff]; intro x hx; simp only [t₁, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      rcases hSf₁_gap x hx with hxb | hcx
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxb)
          (hxb.eq_or_lt.elim (fun h ↦ (odd_pow_neg hm₁_odd (sub_neg.mpr (h ▸ hbc₁))).le)
            fun h ↦ (odd_pow_neg hm₁_odd (sub_neg.mpr (h.trans hbc₁))).le)
      · exact mul_nonneg (sub_nonneg.mpr (hbc₁.le.trans hcx)) (pow_nonneg (sub_nonneg.mpr hcx) m₁)
    have ht₁_pos_lt : ∀ y < b_i, 0 < t₁.eval y := fun y hy ↦ by
      simp only [t₁, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hy)
        (odd_pow_neg hm₁_odd (sub_neg.mpr (hy.trans hbc₁)))
    have ht₁_pos_gt : ∀ y, c₁ < y → 0 < t₁.eval y := fun y hy ↦ by
      simp only [t₁, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact mul_pos (sub_pos.mpr (hbc₁.trans hy)) (pow_pos (sub_pos.mpr hy) m₁)
    have ht₂_pos : t₂ ∈ posSet (uniBasicClosedSet ({f₁} : Set K[X])) := by
      rw [mem_posSet_iff]; intro x hx
      rcases hSf₁_gap x hx with hxb | hcx
      · rcases hxb.eq_or_lt with rfl | hxb'
        · obtain ⟨l₀, _, hl₀b, _, hLf₁, _⟩ := f₁.exists_derivSignLeft_derivSignRight x
          refine eval_nonneg_of_pos_Ioo_left hl₀b fun y hy ↦ ?_
          have hfy : 0 < f₁.eval y := sign_eq_one_iff.mp ((hLf₁ y hy).trans (hf₁_L_b.trans hg₁L))
          rw [hf₁_fac, eval_mul] at hfy
          exact (mul_nonneg_iff_of_pos_left (ht₁_pos_lt y hy.2)).mp hfy.le
        · have hfx := hx f₁ (Set.mem_singleton f₁); rw [hf₁_fac, eval_mul] at hfx
          exact (mul_nonneg_iff_of_pos_left (ht₁_pos_lt x hxb')).mp hfx
      · rcases hcx.eq_or_lt with rfl | hcx'
        · obtain ⟨_, u₀, _, hc₁u, _, hRf₁⟩ := f₁.exists_derivSignLeft_derivSignRight c₁
          refine eval_nonneg_of_pos_Ioo_right hc₁u fun y hy ↦ ?_
          have hfy : 0 < f₁.eval y := sign_eq_one_iff.mp ((hRf₁ y hy).trans hf₁_Rc₁)
          rw [hf₁_fac, eval_mul] at hfy
          exact (mul_nonneg_iff_of_pos_left (ht₁_pos_gt y hy.1)).mp hfy.le
        · have hfx := hx f₁ (Set.mem_singleton f₁); rw [hf₁_fac, eval_mul] at hfx
          exact (mul_nonneg_iff_of_pos_left (ht₁_pos_gt x hcx')).mp hfx
    exact ⟨c₁, m₁, hbc₁, hc₁a₁, hm₁_odd,
      factor_mem_quadraticModuleClosure ⟨B₀, hB₀⟩ hf₁_fac hf₁_ne hf₁_qm hcop_t ht₁_pos ht₂_pos⟩

private lemma right_half_gap_factor_mem {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    {b_i a₁ : K} (hba : b_i < a₁) (hb_mem : b_i ∈ uniBasicClosedSet (G : Set K[X]))
    (ha_mem : a₁ ∈ uniBasicClosedSet (G : Set K[X]))
    {g₂ : K[X]} (hg₂ : g₂ ∈ G) (hg₂a : g₂.eval a₁ = 0) (hg₂'a : 0 < g₂.derivative.eval a₁) :
    ∃ (c₂ : K) (m₂ : ℕ), b_i ≤ c₂ ∧ c₂ < a₁ ∧ Odd m₂ ∧
      (X - C c₂) ^ m₂ * (X - C a₁) ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) := by
  classical
  let G' : Finset K[X] := G.image compNeg
  have hG'_mem : ∀ x : K, x ∈ uniBasicClosedSet (G' : Set K[X]) ↔
      -x ∈ uniBasicClosedSet (G : Set K[X]) := fun x ↦ by
    simp only [mem_uniBasicClosedSet_iff, Finset.mem_coe, G', Finset.mem_image]
    exact ⟨fun h g hg ↦ by simpa [eval_compNeg] using h (compNeg g) ⟨g, hg, rfl⟩,
      fun h g' hg' ↦ by rcases hg' with ⟨g, hg, rfl⟩; simpa [eval_compNeg] using h g hg⟩
  obtain ⟨B, hB⟩ := hbd
  have hbd' : ∃ B' : K, ∀ x ∈ uniBasicClosedSet (G' : Set K[X]), |x| ≤ B' :=
    ⟨B, fun x hx ↦ by simpa [abs_neg] using hB (-x) ((hG'_mem x).mp hx)⟩
  obtain ⟨c₂', m₂, hc₂'_gt, hc₂'_le, hm₂_odd, hmem'⟩ := left_half_gap_factor_mem hbd'
    (neg_lt_neg hba) (by rwa [hG'_mem, neg_neg]) (by rwa [hG'_mem, neg_neg])
    (Finset.mem_image_of_mem compNeg hg₂) (by simp [eval_compNeg, hg₂a])
    (by rw [derivative_compNeg, eval_neg, eval_compNeg, neg_neg, neg_lt_zero]; exact hg₂'a)
  have him := compNeg_mem_quadraticModuleClosure_image hmem'
  have hm₂_pow : compNeg ((X - C (-a₁)) * (X - C c₂') ^ m₂) =
      (X - C (-c₂')) ^ m₂ * (X - C a₁) := by
    rw [← compNegRingHom_apply, map_mul, map_pow, compNegRingHom_apply, compNegRingHom_apply,
      compNeg_X_sub_C, compNeg_X_sub_C, neg_neg, hm₂_odd.neg_pow, neg_mul_neg, mul_comm]
  rw [compNeg_image_compNeg G, hm₂_pow] at him
  exact ⟨-c₂', m₂, le_neg.mp hc₂'_le, neg_lt.mp hc₂'_gt, hm₂_odd, him⟩

private lemma quad_of_left_exponent_and_right {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    {b_i c₂ a₁ : K} {m₁ m₂ : ℕ} (hbc₂ : b_i ≤ c₂) (hc₂a₁ : c₂ < a₁)
    (hm₁ : Odd m₁) (hm₂ : Odd m₂)
    (hp₁ : (X - C b_i) * (X - C a₁) ^ m₁ ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]))
    (hp₂ : (X - C c₂) ^ m₂ * (X - C a₁) ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X])) :
    (X - C b_i) * (X - C a₁) ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) := by
  have hm₁_pos : 1 ≤ m₁ := by obtain ⟨t, ht⟩ := hm₁; omega
  rcases eq_or_lt_of_le hm₁_pos with rfl | hm₁_gt
  · simpa using hp₁
  have hm₁_even : Even (m₁ - 1) := by obtain ⟨t, ht⟩ := hm₁; exact ⟨t, by omega⟩
  have hm₂_pos : 1 ≤ m₂ := by obtain ⟨t, ht⟩ := hm₂; omega
  have hm₂_even : Even (m₂ - 1) := by obtain ⟨t, ht⟩ := hm₂; exact ⟨t, by omega⟩
  have hba : b_i < a₁ := hbc₂.trans_lt hc₂a₁
  have hpow₁ : (X - C a₁) ^ m₁ = (X - C a₁) * (X - C a₁) ^ (m₁ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm₁_pos, pow_succ']
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (G : Set K[X])
  rcases hbc₂.eq_or_lt with rfl | hlt
  · rcases eq_or_lt_of_le hm₂_pos with rfl | hm₂_gt
    · simpa using hp₂
    · have hpow₂ : (X - C b_i) ^ m₂ = (X - C b_i) * (X - C b_i) ^ (m₂ - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm₂_pos, pow_succ']
      let t₁ : K[X] := (X - C b_i) * (X - C a₁)
      let t₂ : K[X] := (X - C a₁) ^ (m₁ - 1) + (X - C b_i) ^ (m₂ - 1)
      let q : K[X] := (X - C b_i) * (X - C a₁) ^ m₁ + (X - C b_i) ^ m₂ * (X - C a₁)
      have hq_qm : q ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) :=
        (AddSubmonoid.quadraticModuleClosure _).add_mem hp₁ hp₂
      have hq_fac : q = t₁ * t₂ := by dsimp [q, t₁, t₂]; rw [hpow₁, hpow₂]; ring
      have ht₂_pos : ∀ x : K, 0 < t₂.eval x := fun x ↦ by
        simp only [t₂, eval_add, eval_pow, eval_sub, eval_X, eval_C]
        obtain ⟨k₁, hk₁⟩ := hm₁_even
        obtain ⟨k₂, hk₂⟩ := hm₂_even
        have hk₁_pos : 1 ≤ k₁ := by omega
        have hk₂_pos : 1 ≤ k₂ := by omega
        have h1 : 0 ≤ (x - a₁) ^ (m₁ - 1) := by
          rw [hk₁, ← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg _) _
        have h2 : 0 ≤ (x - b_i) ^ (m₂ - 1) := by
          rw [hk₂, ← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg _) _
        rcases eq_or_ne x a₁ with rfl | hne
        · linarith [pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hba.ne')) k₂,
            show (x - b_i) ^ (m₂ - 1) = ((x - b_i) ^ 2) ^ k₂ by rw [hk₂, ← two_mul, pow_mul]]
        · linarith [pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) k₁,
            show (x - a₁) ^ (m₁ - 1) = ((x - a₁) ^ 2) ^ k₁ by rw [hk₁, ← two_mul, pow_mul]]
      have hq_ne : q ≠ 0 := fun h0 ↦ by
        have h1 := congrArg (eval (b_i - 1)) h0
        rw [hq_fac, eval_mul, eval_zero] at h1
        have ht1 : t₁.eval (b_i - 1) ≠ 0 := by
          simp only [t₁, eval_mul, eval_sub, eval_X, eval_C]
          exact mul_ne_zero (by linarith) (by linarith)
        exact mul_ne_zero ht1 (ht₂_pos (b_i - 1)).ne' h1
      have hcop : IsCoprime t₁ t₂ := by
        refine IsCoprime.mul_left ?_ ?_ <;> rw [isCoprime_X_sub_C_left_iff]
        exacts [(ht₂_pos b_i).ne', (ht₂_pos a₁).ne']
      exact factor_mem_quadraticModuleClosure hbd hq_fac hq_ne hq_qm hcop
        (mem_posSet_iff.mpr fun x hx ↦ by
          have hqx := hx q (Set.mem_singleton q); rw [hq_fac, eval_mul] at hqx
          exact (mul_nonneg_iff_of_pos_right (ht₂_pos x)).mp hqx)
        (mem_posSet_iff.mpr fun x _ ↦ (ht₂_pos x).le)
  · let α : K := (a₁ - c₂) ^ m₁ / (2 * (c₂ - b_i) ^ (m₂ + 1) * (a₁ - b_i))
    have hα_pos : 0 < α := div_pos (pow_pos (sub_pos.mpr hc₂a₁) m₁)
      (mul_pos (mul_pos two_pos (pow_pos (sub_pos.mpr hlt) (m₂ + 1))) (sub_pos.mpr hba))
    let q : K[X] := (X - C b_i) * (X - C a₁) ^ m₁ +
      C α * (X - C b_i) ^ 2 * ((X - C c₂) ^ m₂ * (X - C a₁))
    let t₁ : K[X] := (X - C b_i) * (X - C a₁)
    let t₂ : K[X] := (X - C a₁) ^ (m₁ - 1) + C α * (X - C b_i) * (X - C c₂) ^ m₂
    have hq_qm : q ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) :=
      (AddSubmonoid.quadraticModuleClosure _).add_mem hp₁
        (hqm.isSumSq_mul_mem ((isSumSq_C_of_nonneg hα_pos.le).mul (IsSquare.sq _).isSumSq) hp₂)
    have hq_fac : q = t₁ * t₂ := by dsimp [q, t₁, t₂]; rw [hpow₁]; ring
    have ht₂_bi : 0 < t₂.eval b_i := by
      simp only [t₂, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, mul_zero,
        zero_mul, add_zero]
      obtain ⟨k₁, hk₁⟩ := hm₁_even
      rw [hk₁, ← two_mul, pow_mul]
      exact pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hba.ne)) k₁
    have ht₂_a₁ : 0 < t₂.eval a₁ := by
      simp only [t₂, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
        zero_pow (by omega : m₁ - 1 ≠ 0), zero_add]
      exact mul_pos (mul_pos hα_pos (sub_pos.mpr hba)) (pow_pos (sub_pos.mpr hc₂a₁) m₂)
    have hq_neg_Ioo : ∀ x ∈ Set.Ioo b_i a₁, q.eval x < 0 := fun x hx ↦ by
      have hp₁_neg : (x - b_i) * (x - a₁) ^ m₁ = -((x - b_i) * (a₁ - x) ^ m₁) := by
        rw [show x - a₁ = -(a₁ - x) by ring, hm₁.neg_pow]; ring
      simp only [q, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      rcases lt_or_ge c₂ x with hcx | hxc
      · have hp₁x : (x - b_i) * (x - a₁) ^ m₁ < 0 :=
          mul_neg_of_pos_of_neg (sub_pos.mpr hx.1) (odd_pow_neg hm₁ (sub_neg.mpr hx.2))
        have hp₂x : α * (x - b_i) ^ 2 * ((x - c₂) ^ m₂ * (x - a₁)) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos hα_pos (pow_pos (sub_pos.mpr hx.1) 2))
            (mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr hcx) m₂) (sub_neg.mpr hx.2))
        linarith
      · have hax : a₁ - c₂ ≤ a₁ - x := by linarith
        have hp₁_le : (x - b_i) * (x - a₁) ^ m₁ ≤ -(x - b_i) * (a₁ - c₂) ^ m₁ := by
          rw [hp₁_neg]
          have hpow : (a₁ - c₂) ^ m₁ ≤ (a₁ - x) ^ m₁ :=
            pow_le_pow_left₀ (sub_nonneg.mpr hc₂a₁.le) hax m₁
          nlinarith [sub_pos.mpr hx.1]
        have hp₂_eq : (x - c₂) ^ m₂ * (x - a₁) = (c₂ - x) ^ m₂ * (a₁ - x) := by
          rw [show x - c₂ = -(c₂ - x) by ring, show x - a₁ = -(a₁ - x) by ring, hm₂.neg_pow]
          ring
        have hbd2 : α * (x - b_i) * (c₂ - x) ^ m₂ * (a₁ - x) ≤ (a₁ - c₂) ^ m₁ / 2 := by
          have h1 : x - b_i ≤ c₂ - b_i := by linarith
          have h2 : (c₂ - x) ^ m₂ ≤ (c₂ - b_i) ^ m₂ :=
            pow_le_pow_left₀ (sub_nonneg.mpr hxc) (by linarith [hx.1]) m₂
          have h3 : a₁ - x ≤ a₁ - b_i := by linarith [hx.1]
          have hmul1 : (x - b_i) * (c₂ - x) ^ m₂ ≤ (c₂ - b_i) ^ (m₂ + 1) := by
            rw [pow_succ']
            exact mul_le_mul h1 h2 (pow_nonneg (sub_nonneg.mpr hxc) m₂) (sub_nonneg.mpr hlt.le)
          have hmul2 : (x - b_i) * (c₂ - x) ^ m₂ * (a₁ - x) ≤
              (c₂ - b_i) ^ (m₂ + 1) * (a₁ - b_i) :=
            mul_le_mul hmul1 h3 (sub_nonneg.mpr hx.2.le)
              (pow_nonneg (sub_nonneg.mpr hlt.le) _)
          have hmul3 := mul_le_mul_of_nonneg_left hmul2 hα_pos.le
          have hden : (c₂ - b_i) ^ (m₂ + 1) * (a₁ - b_i) ≠ 0 :=
            (mul_pos (pow_pos (sub_pos.mpr hlt) (m₂ + 1)) (sub_pos.mpr hba)).ne'
          calc α * (x - b_i) * (c₂ - x) ^ m₂ * (a₁ - x)
              = α * ((x - b_i) * (c₂ - x) ^ m₂ * (a₁ - x)) := by ring
            _ ≤ α * ((c₂ - b_i) ^ (m₂ + 1) * (a₁ - b_i)) := hmul3
            _ = (a₁ - c₂) ^ m₁ / 2 := by dsimp [α]; field_simp [hden]
        have hp₂_le : α * (x - b_i) ^ 2 * ((x - c₂) ^ m₂ * (x - a₁)) ≤
            (x - b_i) * ((a₁ - c₂) ^ m₁ / 2) := by
          rw [hp₂_eq]
          have := mul_le_mul_of_nonneg_left hbd2 (sub_pos.mpr hx.1).le
          linarith [show α * (x - b_i) ^ 2 * ((c₂ - x) ^ m₂ * (a₁ - x)) =
              (x - b_i) * (α * (x - b_i) * (c₂ - x) ^ m₂ * (a₁ - x)) by ring]
        have hpos_half : 0 < (x - b_i) * ((a₁ - c₂) ^ m₁ / 2) :=
          mul_pos (sub_pos.mpr hx.1) (half_pos (pow_pos (sub_pos.mpr hc₂a₁) m₁))
        linarith
    have hq_ne : q ≠ 0 := fun h0 ↦ by
      have hneg := hq_neg_Ioo c₂ ⟨hlt, hc₂a₁⟩
      simp [h0] at hneg
    have hcop : IsCoprime t₁ t₂ := by
      refine IsCoprime.mul_left ?_ ?_ <;> rw [isCoprime_X_sub_C_left_iff]
      exacts [ht₂_bi.ne', ht₂_a₁.ne']
    have hSq_gap : ∀ x ∈ uniBasicClosedSet ({q} : Set K[X]), x ≤ b_i ∨ a₁ ≤ x := fun x hx ↦
      by_contra fun hnot ↦ by
        rw [not_or, not_le, not_le] at hnot
        exact (hq_neg_Ioo x hnot).not_ge (hx q (Set.mem_singleton q))
    have ht₁_pos : t₁ ∈ posSet (uniBasicClosedSet ({q} : Set K[X])) := by
      rw [mem_posSet_iff]; intro x hx; simp only [t₁, eval_mul, eval_sub, eval_X, eval_C]
      rcases hSq_gap x hx with hxb | hax
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxb)
          (sub_nonpos.mpr (hxb.trans hba.le))
      · exact mul_nonneg (sub_nonneg.mpr (hba.le.trans hax)) (sub_nonneg.mpr hax)
    have ht₂_pos : t₂ ∈ posSet (uniBasicClosedSet ({q} : Set K[X])) := by
      rw [mem_posSet_iff]; intro x hx
      rcases hSq_gap x hx with hxb | hax
      · rcases hxb.eq_or_lt with rfl | hxb'
        · exact ht₂_bi.le
        · have hqx := hx q (Set.mem_singleton q); rw [hq_fac, eval_mul] at hqx
          have ht1x : 0 < t₁.eval x := by
            simp only [t₁, eval_mul, eval_sub, eval_X, eval_C]
            exact mul_pos_of_neg_of_neg (sub_neg.mpr hxb') (sub_neg.mpr (hxb'.trans hba))
          exact (mul_nonneg_iff_of_pos_left ht1x).mp hqx
      · rcases hax.eq_or_lt with rfl | hax'
        · exact ht₂_a₁.le
        · have hqx := hx q (Set.mem_singleton q); rw [hq_fac, eval_mul] at hqx
          have ht1x : 0 < t₁.eval x := by
            simp only [t₁, eval_mul, eval_sub, eval_X, eval_C]
            exact mul_pos (sub_pos.mpr (hba.trans hax')) (sub_pos.mpr hax')
          exact (mul_nonneg_iff_of_pos_left ht1x).mp hqx
    exact factor_mem_quadraticModuleClosure hbd hq_fac hq_ne hq_qm hcop ht₁_pos ht₂_pos

private lemma quad_of_right_exponent_and_left {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    {b_i c₁ a₁ : K} {m₁ m₂ : ℕ} (hbc₁ : b_i < c₁) (hc₁a₁ : c₁ ≤ a₁)
    (hm₁ : Odd m₁) (hm₂ : Odd m₂)
    (hp₁ : (X - C b_i) * (X - C c₁) ^ m₁ ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]))
    (hp₂ : (X - C b_i) ^ m₂ * (X - C a₁) ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X])) :
    (X - C b_i) * (X - C a₁) ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) := by
  classical
  let G' : Finset K[X] := G.image compNeg
  have hG'_mem : ∀ x : K, x ∈ uniBasicClosedSet (G' : Set K[X]) ↔
      -x ∈ uniBasicClosedSet (G : Set K[X]) := fun x ↦ by
    simp only [mem_uniBasicClosedSet_iff, Finset.mem_coe, G', Finset.mem_image]
    exact ⟨fun h g hg ↦ by simpa [eval_compNeg] using h (compNeg g) ⟨g, hg, rfl⟩,
      fun h g' hg' ↦ by rcases hg' with ⟨g, hg, rfl⟩; simpa [eval_compNeg] using h g hg⟩
  obtain ⟨B, hB⟩ := hbd
  have hbd' : ∃ B' : K, ∀ x ∈ uniBasicClosedSet (G' : Set K[X]), |x| ≤ B' :=
    ⟨B, fun x hx ↦ by simpa [abs_neg] using hB (-x) ((hG'_mem x).mp hx)⟩
  have hp₁' : (X - C (-c₁)) ^ m₁ * (X - C (-b_i)) ∈
      AddSubmonoid.quadraticModuleClosure (G' : Set K[X]) := by
    have him := compNeg_mem_quadraticModuleClosure_image hp₁
    have heq : compNeg ((X - C b_i) * (X - C c₁) ^ m₁) = (X - C (-c₁)) ^ m₁ * (X - C (-b_i)) := by
      rw [← compNegRingHom_apply, map_mul, map_pow, compNegRingHom_apply, compNegRingHom_apply,
        compNeg_X_sub_C, compNeg_X_sub_C, hm₁.neg_pow, neg_mul_neg, mul_comm]
    rwa [heq, show compNeg '' (G : Set K[X]) = (G' : Set K[X]) by simp [G']] at him
  have hp₂' : (X - C (-a₁)) * (X - C (-b_i)) ^ m₂ ∈
      AddSubmonoid.quadraticModuleClosure (G' : Set K[X]) := by
    have him := compNeg_mem_quadraticModuleClosure_image hp₂
    have heq : compNeg ((X - C b_i) ^ m₂ * (X - C a₁)) = (X - C (-a₁)) * (X - C (-b_i)) ^ m₂ := by
      rw [← compNegRingHom_apply, map_mul, map_pow, compNegRingHom_apply, compNegRingHom_apply,
        compNeg_X_sub_C, compNeg_X_sub_C, hm₂.neg_pow, neg_mul_neg, mul_comm]
    rwa [heq, show compNeg '' (G : Set K[X]) = (G' : Set K[X]) by simp [G']] at him
  have hmem' := quad_of_left_exponent_and_right hbd' (neg_le_neg hc₁a₁) (neg_lt_neg hbc₁) hm₂ hm₁
    hp₂' hp₁'
  have him := compNeg_mem_quadraticModuleClosure_image hmem'
  have heq : compNeg ((X - C (-a₁)) * (X - C (-b_i))) = (X - C b_i) * (X - C a₁) := by
    rw [← compNegRingHom_apply, map_mul, compNegRingHom_apply, compNegRingHom_apply,
      compNeg_X_sub_C, compNeg_X_sub_C, neg_neg, neg_neg, neg_mul_neg, mul_comm]
  rwa [compNeg_image_compNeg G, heq] at him

/-- **Section 4.5.2 (quadratic natural generator)** (`main.tex:1613-1681`):
if `S = uniBasicClosedSet (G : Set K[X]) = unionIcc a b` is bounded (`m + 1` intervals),
`i + 1 < m + 1`, `g₁ ∈ G` satisfies `g₁(b i) = 0 ∧ g₁'(b i) < 0`, `g₂ ∈ G` satisfies
`g₂(a (i + 1)) = 0 ∧ 0 < g₂'(a (i + 1))`, and both endpoint linear factors `X - C (a 0)` and
`-(X - C (b (Fin.last m)))` lie in `QM(G)`, then `(X - C (b i)) * (X - C (a (i + 1))) ∈ QM(G)`. -/
theorem gap_quadratic_naturalGenerator_mem {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    {m : ℕ} {a b : Fin (m + 1) → K} (ho : IsOrderedIntervalFamily a b)
    (hS : uniBasicClosedSet (G : Set K[X]) = unionIcc a b)
    {i : ℕ} (hi : i + 1 < m + 1)
    (hg₁ : ∃ g₁ ∈ G, g₁.eval (b ⟨i, by omega⟩) = 0 ∧ g₁.derivative.eval (b ⟨i, by omega⟩) < 0)
    (hg₂ : ∃ g₂ ∈ G, g₂.eval (a ⟨i + 1, hi⟩) = 0 ∧ 0 < g₂.derivative.eval (a ⟨i + 1, hi⟩))
    (hL : X - C (a 0) ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]))
    (hR : -(X - C (b (Fin.last m))) ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X])) :
    (X - C (b ⟨i, by omega⟩)) * (X - C (a ⟨i + 1, hi⟩)) ∈
      AddSubmonoid.quadraticModuleClosure (G : Set K[X]) := by
  let bi : K := b ⟨i, by omega⟩
  let ai1 : K := a ⟨i + 1, hi⟩
  have hba : bi < ai1 :=
    (isOrderedIntervalFamily_iff.mp ho).2 ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp [Fin.lt_def])
  have hb_mem : bi ∈ uniBasicClosedSet (G : Set K[X]) :=
    hS ▸ mem_unionIcc_iff.mpr ⟨⟨i, by omega⟩, (isOrderedIntervalFamily_iff.mp ho).1 _, le_rfl⟩
  have ha_mem : ai1 ∈ uniBasicClosedSet (G : Set K[X]) :=
    hS ▸ mem_unionIcc_iff.mpr ⟨⟨i + 1, hi⟩, le_rfl, (isOrderedIntervalFamily_iff.mp ho).1 _⟩
  obtain ⟨g₁, hg₁_mem, hg₁b, hg₁'b⟩ := hg₁
  obtain ⟨g₂, hg₂_mem, hg₂a, hg₂'a⟩ := hg₂
  obtain ⟨c₁, m₁, hbc₁, hc₁a₁, hm₁_odd, hp₁⟩ :=
    left_half_gap_factor_mem hbd hba hb_mem ha_mem hg₁_mem hg₁b hg₁'b
  obtain ⟨c₂, m₂, hbc₂, hc₂a₁, hm₂_odd, hp₂⟩ :=
    right_half_gap_factor_mem hbd hba hb_mem ha_mem hg₂_mem hg₂a hg₂'a
  rcases hc₁a₁.eq_or_lt with rfl | hc₁_lt
  · exact quad_of_left_exponent_and_right hbd hbc₂ hc₂a₁ hm₁_odd hm₂_odd hp₁ hp₂
  · rcases hbc₂.eq_or_lt with rfl | hc₂_gt
    · exact quad_of_right_exponent_and_left hbd hbc₁ hc₁_lt.le hm₁_odd hm₂_odd hp₁ hp₂
    · have ha₀bi : a 0 ≤ bi :=
        (isLeftEndpoint_iff_forall_le.mp ((isLeftEndpoint_unionIcc_iff ho).mpr rfl)).2 bi
          (hS ▸ hb_mem)
      have ha₁bm : ai1 ≤ b (Fin.last m) :=
        (isRightEndpoint_iff_forall_le.mp ((isRightEndpoint_unionIcc_iff ho).mpr rfl)).2 ai1
          (hS ▸ ha_mem)
      rcases lt_or_ge c₂ c₁ with hc₂₁ | hc₁₂
      · exact qm_le_of_subset (by
          rintro p (rfl | rfl | rfl | rfl) <;> assumption)
          (quadratic_factor_crossed_roots_mem ha₀bi hc₂_gt hc₂₁ hc₁_lt ha₁bm hm₁_odd hm₂_odd)
      · have hdisj : Disjoint (uniBasicClosedSet (G : Set K[X])) (Set.Ioo bi ai1) := by
          rw [hS, Set.disjoint_left]
          intro x hxS hxIoo
          have hgap := (isGapEndpoints_iff_forall_mem.mp
            ((isGapEndpoints_unionIcc_iff ho).mpr ⟨i, hi, rfl, rfl⟩)).2.2.2 x hxS
          rcases hgap with hxb | hxa
          · exact hxIoo.1.not_ge hxb
          · exact hxIoo.2.not_ge hxa
        exact quadratic_factor_ordered_roots_mem_of_disjoint hbd ha₀bi hbc₁ hc₁₂ hc₂a₁ ha₁bm
          hm₁_odd hm₂_odd hdisj hL hp₁ hp₂ hR

end QuadraticNaturalGenerators

/-! ### Part 3: Empty-Locus Certificate (`main.tex:1683-1734`) -/

section EmptyLocus

private lemma eval_le_of_mem_uIcc_no_roots {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {p : K[X]} {x₀ x : K} (hx₀ : 0 ≤ p.eval x₀)
    (hno : ∀ y ∈ Set.uIcc x₀ x, y ≠ x → p.eval y ≠ 0) : 0 ≤ p.eval x := by
  rcases lt_trichotomy x₀ x with hlt | rfl | hgt
  · have hx₀_ne : p.eval x₀ ≠ 0 := hno x₀ (Set.left_mem_uIcc) hlt.ne
    have hx₀_pos : 0 < p.eval x₀ := lt_of_le_of_ne hx₀ hx₀_ne.symm
    refine eval_nonneg_of_pos_Ioo_left hlt fun t ht ↦ ?_
    have hno' : ∀ y ∈ Set.Icc x₀ t, p.eval y ≠ 0 := fun y hy ↦
      hno y (Set.uIcc_of_le hlt.le ▸ ⟨hy.1, hy.2.trans ht.2.le⟩) (hy.2.trans_lt ht.2).ne
    exact (pos_of_mul_pos_right (p.eval_mul_pos_of_no_roots ht.1.le hno') hx₀_pos.le).le
  · exact hx₀
  · have hx₀_ne : p.eval x₀ ≠ 0 := hno x₀ (Set.left_mem_uIcc) hgt.ne'
    have hx₀_pos : 0 < p.eval x₀ := lt_of_le_of_ne hx₀ hx₀_ne.symm
    refine eval_nonneg_of_pos_Ioo_right hgt fun t ht ↦ ?_
    have hno' : ∀ y ∈ Set.Icc t x₀, p.eval y ≠ 0 := fun y hy ↦
      hno y (Set.uIcc_of_ge hgt.le ▸ ⟨ht.1.le.trans hy.1, hy.2⟩) (ht.1.trans_le hy.1).ne'
    exact (pos_of_mul_pos_left (p.eval_mul_pos_of_no_roots ht.2.le hno') hx₀_pos.le).le

private lemma min_poly_on_Icc {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (G : Finset K[X]) (hG : G.Nonempty)
    (hemp : uniBasicClosedSet (G : Set K[X]) = ∅) {u v : K} (huv : u < v)
    (hno : ∀ g ∈ G, ∀ h ∈ G, g ≠ h → ∀ y ∈ Set.Ioo u v, (h - g).eval y ≠ 0) :
    ∃ w : K, w < 0 ∧ ∀ x ∈ Set.Icc u v, ∃ g ∈ G, g.eval x ≤ w := by
  let x₀ : K := (u + v) / 2
  have hx₀ : x₀ ∈ Set.Ioo u v := ⟨left_lt_add_div_two.mpr huv, add_div_two_lt_right.mpr huv⟩
  obtain ⟨g₀, hg₀, hmin⟩ := G.exists_min_image (fun g ↦ g.eval x₀) hG
  have hg₀_le : ∀ h ∈ G, ∀ x ∈ Set.Icc u v, g₀.eval x ≤ h.eval x := fun h hh x hx ↦ by
    rcases eq_or_ne g₀ h with rfl | hne
    · exact le_rfl
    · rw [← sub_nonneg, ← eval_sub]
      refine eval_le_of_mem_uIcc_no_roots (by rw [eval_sub, sub_nonneg]; exact hmin h hh)
        fun y hy hyx ↦ hno g₀ hg₀ h hh hne y ?_
      rcases Set.mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨hx₀.1.trans_le h1, (lt_of_le_of_ne h2 hyx).trans_le hx.2⟩
      · exact ⟨hx.1.trans_lt (lt_of_le_of_ne h1 hyx.symm), h2.trans_lt hx₀.2⟩
  have hg₀_neg : ∀ x ∈ Set.Icc u v, g₀.eval x < 0 := fun x hx ↦ by
    by_contra! hnn
    have hxG : x ∈ uniBasicClosedSet (G : Set K[X]) := fun h hh ↦ hnn.trans (hg₀_le h hh x hx)
    simp [hemp] at hxG
  obtain ⟨xm, hxm, hmax⟩ := g₀.exists_isMaxOn_Icc huv.le
  exact ⟨g₀.eval xm, hg₀_neg xm hxm, fun x hx ↦ ⟨g₀, hg₀, hmax hx⟩⟩

private lemma bounded_above_neg_Iic {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] {p : K[X]} {a : K} (hp : ∀ x ≤ a, p.eval x < 0) :
    ∃ w : K, w < 0 ∧ ∀ x ≤ a, p.eval x ≤ w := by
  by_cases hdeg : p.natDegree = 0
  · refine ⟨p.eval a, hp a le_rfl, fun x _ ↦ ?_⟩
    rw [eq_C_of_natDegree_eq_zero hdeg, eval_C, eval_C]
  · have hdeg_pos : 0 < p.natDegree := Nat.pos_of_ne_zero hdeg
    let q : K[X] := -p - C ((-p).eval a + 1)
    have hlt_deg : (-C ((-p).eval a + 1) : K[X]).degree < (-p).degree := by
      rw [degree_neg, degree_neg]
      exact degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hdeg_pos)
    have hq_deg : q.natDegree = p.natDegree := by
      dsimp [q]; rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt hlt_deg, natDegree_neg]
    have hq_lc : q.leadingCoeff = (-p).leadingCoeff := by
      dsimp [q]; rw [sub_eq_add_neg, leadingCoeff_add_of_degree_lt' hlt_deg]
    obtain ⟨B₁, hB₁⟩ := (-p).exists_sign_atBot
    let z := min a B₁ - 1
    have hpz_pos : 0 < (-p).eval z := by
      rw [eval_neg, neg_pos]; exact hp z ((sub_one_lt _).le.trans (min_le_left _ _))
    have hs_pos : 0 < (-p).leadingCoeff * (-1) ^ (-p).natDegree := by
      have hs := hB₁ z ((sub_one_lt _).trans_le (min_le_right _ _))
      rw [sign_pos hpz_pos] at hs
      exact sign_eq_one_iff.mp hs.symm
    obtain ⟨B₂, hB₂⟩ := q.exists_sign_atBot
    let l : K := min a (B₂ - 1)
    have hq_pos : ∀ x < l, p.eval x ≤ p.eval a - 1 := fun x hx ↦ by
      have hs := hB₂ x (hx.trans_le ((min_le_right _ _).trans (sub_one_lt B₂).le))
      rw [hq_deg, ← natDegree_neg p, hq_lc, sign_pos hs_pos] at hs
      have hqx := sign_eq_one_iff.mp hs
      simp only [q, eval_sub, eval_neg, eval_C] at hqx
      linarith
    obtain ⟨xm, hxm, hmax⟩ := p.exists_isMaxOn_Icc (min_le_left a (B₂ - 1))
    refine ⟨max (p.eval xm) (p.eval a - 1), max_lt (hp xm hxm.2) (by linarith [hp a le_rfl]),
      fun x hxa ↦ ?_⟩
    rcases lt_or_ge x l with hxl | hlx
    · exact (hq_pos x hxl).trans (le_max_right _ _)
    · exact (hmax ⟨hlx, hxa⟩).trans (le_max_left _ _)

private lemma min_poly_on_Iic {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (G : Finset K[X]) (hG : G.Nonempty)
    (hemp : uniBasicClosedSet (G : Set K[X]) = ∅)
    {a : K} (hno : ∀ g ∈ G, ∀ h ∈ G, g ≠ h → ∀ y < a, (h - g).eval y ≠ 0) :
    ∃ w : K, w < 0 ∧ ∀ x ≤ a, ∃ g ∈ G, g.eval x ≤ w := by
  let x₀ : K := a - 1
  have hx₀ : x₀ < a := sub_one_lt a
  obtain ⟨g₀, hg₀, hmin⟩ := G.exists_min_image (fun g ↦ g.eval x₀) hG
  have hg₀_le : ∀ h ∈ G, ∀ x ≤ a, g₀.eval x ≤ h.eval x := fun h hh x hx ↦ by
    rcases eq_or_ne g₀ h with rfl | hne
    · exact le_rfl
    · rw [← sub_nonneg, ← eval_sub]
      refine eval_le_of_mem_uIcc_no_roots (by rw [eval_sub, sub_nonneg]; exact hmin h hh)
        fun y hy hyx ↦ hno g₀ hg₀ h hh hne y ?_
      rcases Set.mem_uIcc.mp hy with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact (lt_of_le_of_ne h2 hyx).trans_le hx
      · exact h2.trans_lt hx₀
  have hg₀_neg : ∀ x ≤ a, g₀.eval x < 0 := fun x hx ↦ by
    by_contra! hnn
    have hxG : x ∈ uniBasicClosedSet (G : Set K[X]) := fun h hh ↦ hnn.trans (hg₀_le h hh x hx)
    simp [hemp] at hxG
  obtain ⟨w, hw, hbd⟩ := bounded_above_neg_Iic hg₀_neg
  exact ⟨w, hw, fun x hx ↦ ⟨g₀, hg₀, hbd x hx⟩⟩

private lemma min_poly_on_Ici {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (G : Finset K[X]) (hG : G.Nonempty)
    (hemp : uniBasicClosedSet (G : Set K[X]) = ∅)
    {b : K} (hno : ∀ g ∈ G, ∀ h ∈ G, g ≠ h → ∀ y > b, (h - g).eval y ≠ 0) :
    ∃ w : K, w < 0 ∧ ∀ x ≥ b, ∃ g ∈ G, g.eval x ≤ w := by
  let G' : Finset K[X] := G.image compNeg
  have hG' : G'.Nonempty := hG.image compNeg
  have hemp' : uniBasicClosedSet (G' : Set K[X]) = ∅ := by
    ext x; simp only [Set.mem_empty_iff_false, iff_false, mem_uniBasicClosedSet_iff, Finset.mem_coe,
      G', Finset.mem_image]
    intro h
    have hxG : -x ∈ uniBasicClosedSet (G : Set K[X]) := fun g hg ↦ by
      simpa [eval_compNeg] using h (compNeg g) ⟨g, hg, rfl⟩
    simp [hemp] at hxG
  have hno' : ∀ g' ∈ G', ∀ h' ∈ G', g' ≠ h' → ∀ y < -b, (h' - g').eval y ≠ 0 := by
    intro g' hg' h' hh' hne y hy
    rw [Finset.mem_image] at hg' hh'
    rcases hg' with ⟨g, hg, rfl⟩
    rcases hh' with ⟨h, hh, rfl⟩
    have hgne : g ≠ h := fun heq ↦ hne (congrArg compNeg heq)
    rw [eval_sub, eval_compNeg, eval_compNeg, ← eval_sub]
    exact hno g hg h hh hgne (-y) (by linarith)
  obtain ⟨w, hw, hbd⟩ := min_poly_on_Iic G' hG' hemp' hno'
  refine ⟨w, hw, fun x hx ↦ ?_⟩
  obtain ⟨g', hg', hle⟩ := hbd (-x) (by linarith)
  rw [Finset.mem_image] at hg'
  obtain ⟨g, hg, rfl⟩ := hg'
  rw [eval_compNeg, neg_neg] at hle
  exact ⟨g, hg, hle⟩

private lemma min_poly_on_univ {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (G : Finset K[X]) (hG : G.Nonempty)
    (hemp : uniBasicClosedSet (G : Set K[X]) = ∅)
    (hno : ∀ g ∈ G, ∀ h ∈ G, g ≠ h → ∀ y : K, (h - g).eval y ≠ 0) :
    ∃ w : K, w < 0 ∧ ∀ x : K, ∃ g ∈ G, g.eval x ≤ w := by
  obtain ⟨g₀, hg₀, hmin⟩ := G.exists_min_image (fun g ↦ g.eval 0) hG
  have hg₀_le : ∀ h ∈ G, ∀ x : K, g₀.eval x ≤ h.eval x := fun h hh x ↦ by
    rcases eq_or_ne g₀ h with rfl | hne
    · exact le_rfl
    · rw [← sub_nonneg, ← eval_sub]
      exact eval_le_of_mem_uIcc_no_roots (by rw [eval_sub, sub_nonneg]; exact hmin h hh)
        fun y _ _ ↦ hno g₀ hg₀ h hh hne y
  have hg₀_neg : ∀ x : K, g₀.eval x < 0 := fun x ↦ by
    by_contra! hnn
    have hxG : x ∈ uniBasicClosedSet (G : Set K[X]) := fun h hh ↦ hnn.trans (hg₀_le h hh x)
    simp [hemp] at hxG
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ by have := hg₀_neg 0; simp [h0] at this
  have hS_empty : uniBasicClosedSet ({g₀} : Set K[X]) = ∅ := by
    ext x; simp only [mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq,
      Set.mem_empty_iff_false, iff_false]
    exact (hg₀_neg x).not_ge
  have hbd_g₀ : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({g₀} : Set K[X]), |x| ≤ B :=
    ⟨0, fun x hx ↦ by simp [hS_empty] at hx⟩
  obtain ⟨heven, hlc⟩ := (bounded_uniBasicClosedSet_singleton_iff hg₀_ne).mp hbd_g₀
  obtain ⟨x₀, hx₀⟩ := exists_forall_eval_le_of_even_natDegree (p := -g₀)
    (by rw [leadingCoeff_neg, neg_pos]; exact hlc) (by rwa [natDegree_neg])
  refine ⟨g₀.eval x₀, hg₀_neg x₀, fun x ↦ ⟨g₀, hg₀, ?_⟩⟩
  have h := hx₀ x; simp only [eval_neg, neg_le_neg_iff] at h; exact h

/-- **Section 4.5.3, Empty-Locus Proposition** (`main.tex:1705-1734`):
for any nonempty finite `G : Finset K[X]` over an ordered real closed field `K` (not necessarily
Archimedean) with `uniBasicClosedSet G = ∅`, there exists `ε > 0` such that
`{x : K | ∀ g ∈ G, 0 ≤ g.eval x + ε} = ∅`. -/
theorem empty_locus_exists_eps {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] {G : Finset K[X]} (hG : G.Nonempty)
    (hemp : uniBasicClosedSet (G : Set K[X]) = ∅) :
    ∃ ε : K, 0 < ε ∧ {x : K | ∀ g ∈ G, 0 ≤ g.eval x + ε} = ∅ := by
  classical
  let D : Finset K[X] := ((G ×ˢ G).image fun p ↦ p.1 - p.2).filter (· ≠ 0)
  let Q : K[X] := ∏ q ∈ D, q
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦ (Finset.mem_filter.mp hq).2
  let R : Finset K := Q.roots.toFinset
  have hnot_R : ∀ {g h : K[X]}, g ∈ G → h ∈ G → g ≠ h → ∀ y : K, y ∉ R → (h - g).eval y ≠ 0 :=
    fun {g h} hg hh hne y hyR hy0 ↦ by
      have hd_mem : h - g ∈ D := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(h, g), Finset.mem_product.mpr ⟨hh, hg⟩, rfl⟩,
          sub_ne_zero.mpr hne.symm⟩
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun a : K[X] ↦ a) hd_mem
      have hQy : Q.eval y = 0 := by dsimp only [Q]; rw [hq, eval_mul, hy0, zero_mul]
      exact hyR (Multiset.mem_toFinset.mpr ((mem_roots hQ0).mpr hQy))
  have hbound : ∃ v : K, v < 0 ∧ ∀ x : K, ∃ g ∈ G, g.eval x ≤ v := by
    let r : Fin R.card ↪o K := R.orderEmbOfFin rfl
    have hr_range : ∀ y ∈ R, ∃ i : Fin R.card, r i = y := fun y hy ↦ by
      have : y ∈ Set.range r := by rw [Finset.range_orderEmbOfFin]; exact hy
      exact this
    cases hn : R.card with
    | zero =>
      have hR0 : R = ∅ := Finset.card_eq_zero.mp hn
      exact min_poly_on_univ G hG hemp fun g hg h hh hne y ↦
        hnot_R hg hh hne y (by simp [hR0])
    | succ k =>
      let r' : Fin (k + 1) ↪o K := R.orderEmbOfFin hn
      have hr'_range : ∀ y ∈ R, ∃ i : Fin (k + 1), r' i = y := fun y hy ↦ by
        have : y ∈ Set.range r' := by rw [Finset.range_orderEmbOfFin]; exact hy
        exact this
      obtain ⟨vL, hvL_neg, hL⟩ := min_poly_on_Iic G hG hemp (a := r' 0)
        fun g hg h hh hne y hy ↦ hnot_R hg hh hne y fun hyR ↦ by
          obtain ⟨i, rfl⟩ := hr'_range y hyR
          exact hy.not_ge (r'.monotone (Fin.zero_le i))
      obtain ⟨vR, hvR_neg, hR_bd⟩ := min_poly_on_Ici G hG hemp (b := r' (Fin.last k))
        fun g hg h hh hne y hy ↦ hnot_R hg hh hne y fun hyR ↦ by
          obtain ⟨i, rfl⟩ := hr'_range y hyR
          exact hy.not_ge (r'.monotone (Fin.le_last i))
      have hmid : ∃ vM : K, vM < 0 ∧
          ∀ j : Fin k, ∀ x ∈ Set.Icc (r' j.castSucc) (r' j.succ), ∃ g ∈ G, g.eval x ≤ vM := by
        cases k with
        | zero => exact ⟨-1, by norm_num, fun j ↦ Fin.elim0 j⟩
        | succ m =>
          have hpiece : ∀ j : Fin (m + 1), ∃ w : K, w < 0 ∧
              ∀ x ∈ Set.Icc (r' j.castSucc) (r' j.succ), ∃ g ∈ G, g.eval x ≤ w := fun j ↦
            min_poly_on_Icc G hG hemp (r'.strictMono Fin.castSucc_lt_succ)
              fun g hg h hh hne y hy ↦ hnot_R hg hh hne y fun hyR ↦ by
                obtain ⟨i, rfl⟩ := hr'_range y hyR
                have hlt1 : j.castSucc < i := r'.lt_iff_lt.mp hy.1
                have hlt2 : i < j.succ := r'.lt_iff_lt.mp hy.2
                change (j : ℕ) < (i : ℕ) at hlt1
                change (i : ℕ) < (j : ℕ) + 1 at hlt2
                omega
          choose w hw_neg hw_bd using hpiece
          obtain ⟨j₀, _, hj₀⟩ := Finset.univ.exists_max_image w Finset.univ_nonempty
          refine ⟨w j₀, hw_neg j₀, fun j x hx ↦ ?_⟩
          obtain ⟨g, hg, hle⟩ := hw_bd j x hx
          exact ⟨g, hg, hle.trans (hj₀ j (Finset.mem_univ j))⟩
      obtain ⟨vM, hvM_neg, hM⟩ := hmid
      refine ⟨max (max vL vR) vM, max_lt (max_lt hvL_neg hvR_neg) hvM_neg, fun x ↦ ?_⟩
      rcases le_or_gt x (r' 0) with hx0 | hx0
      · obtain ⟨g, hg, hle⟩ := hL x hx0
        exact ⟨g, hg, hle.trans ((le_max_left _ _).trans (le_max_left _ _))⟩
      · rcases le_or_gt (r' (Fin.last k)) x with hxk | hxk
        · obtain ⟨g, hg, hle⟩ := hR_bd x hxk
          exact ⟨g, hg, hle.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
        · let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ r' i ≤ x
          have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0.le⟩⟩
          let j₀ := S.max' hS
          have hj₀_le : r' j₀ ≤ x := (Finset.mem_filter.mp (S.max'_mem hS)).2
          have hj₀_lt : (j₀ : ℕ) < k := by
            by_contra! hge
            have : j₀ = Fin.last k := Fin.ext (le_antisymm (Nat.le_of_lt_succ j₀.isLt) hge)
            rw [this] at hj₀_le; linarith
          let j : Fin k := ⟨j₀.1, hj₀_lt⟩
          have hj_cast : j.castSucc = j₀ := Fin.ext rfl
          have hxj_succ : x ≤ r' j.succ := le_of_not_gt fun hgt ↦ by
            have hmem : j.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
            have hle := S.le_max' j.succ hmem
            change (j₀ : ℕ) + 1 ≤ (j₀ : ℕ) at hle; omega
          obtain ⟨g, hg, hle⟩ := hM j x ⟨hj_cast ▸ hj₀_le, hxj_succ⟩
          exact ⟨g, hg, hle.trans (le_max_right _ _)⟩
  obtain ⟨v, hv_neg, hv_bd⟩ := hbound
  refine ⟨-v / 2, half_pos (neg_pos.mpr hv_neg), ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
  obtain ⟨g, hg, hle⟩ := hv_bd x
  exact ⟨g, hg, by linarith⟩

/-- **Section 4.5.3 (certificate of `-1` when `S(G) = ∅`)** (`main.tex:1683-1734`):
for any finite `G : Finset K[X]` over an Archimedean real closed field `K` with
`uniBasicClosedSet (G : Set K[X]) = ∅`, `(-1 : K[X]) ∈ AddSubmonoid.quadraticModuleClosure G`. -/
theorem neg_one_mem_quadraticModuleClosure_of_empty {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]}
    (hemp : uniBasicClosedSet (G : Set K[X]) = ∅) :
    (-1 : K[X]) ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) :=
  shang_certificate_posPlus ⟨0, fun x hx ↦ by simp [hemp] at hx⟩
    (mem_posPlusSet_iff.mpr fun x hx ↦ by simp [hemp] at hx)

end EmptyLocus

/-! ### Part 4: Marshall (2005) Theorem 3.2 and End-to-End `algSaturatedCert` -/

section MarshallEndpointCondition

private lemma deriv_eq_zero_of_isSumSq_eval_eq_zero {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {s : K[X]} {r : K} (hs : IsSumSq s) (hsr : s.eval r = 0) :
    s.derivative.eval r = 0 := by
  have hnn : ∀ x : K, 0 ≤ s.eval x := fun x ↦
    eval_nonneg_of_mem_quadraticModuleClosure (G := ∅)
      ((AddSubmonoid.isQuadraticModule_quadraticModuleClosure ∅).mem_of_isSumSq hs) (by simp)
  rcases lt_trichotomy (s.derivative.eval r) 0 with hneg | heq | hpos
  · obtain ⟨_, _, _, _, _, u, _, hru, _, hs_neg⟩ := simple_root_of_derivative_neg hsr hneg
    obtain ⟨y, hy1, hy2⟩ := exists_between hru
    linarith [hnn y, hs_neg y ⟨hy1, hy2⟩]
  · exact heq
  · obtain ⟨_, _, _, _, l, _, hlr, _, hs_neg, _⟩ := simple_root_of_derivative_pos hsr hpos
    obtain ⟨y, hy1, hy2⟩ := exists_between hlr
    linarith [hnn y, hs_neg y ⟨hy1, hy2⟩]

private lemma exists_endpoint_deriv_pos_of_mem_qm {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {G : Finset K[X]} {q : K[X]}
    (hq : q ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]))
    {r : K} (hr : r ∈ uniBasicClosedSet (G : Set K[X])) (hqr : q.eval r = 0)
    (hq'r : 0 < q.derivative.eval r) :
    ∃ g ∈ G, g.eval r = 0 ∧ 0 < g.derivative.eval r := by
  obtain ⟨σ₀, σ, hσ₀, hσ, rfl⟩ := (mem_quadraticModuleClosure_finset_iff G q).mp hq
  have hnn : ∀ s : K[X], IsSumSq s → 0 ≤ s.eval r := fun s hs ↦
    eval_nonneg_of_mem_quadraticModuleClosure (G := ∅)
      ((AddSubmonoid.isQuadraticModule_quadraticModuleClosure ∅).mem_of_isSumSq hs) (by simp)
  have hσ₀_0 : σ₀.eval r = 0 := by
    rw [eval_add, eval_finsetSum] at hqr
    have hsum_nn : 0 ≤ ∑ g ∈ G, (σ g * g).eval r := Finset.sum_nonneg fun g hg ↦ by
      rw [eval_mul]; exact mul_nonneg (hnn _ (hσ g hg)) (hr g hg)
    linarith [hnn σ₀ hσ₀]
  have hterm_0 : ∀ g ∈ G, (σ g).eval r * g.eval r = 0 := fun g hg ↦ by
    rw [eval_add, eval_finsetSum, hσ₀_0, zero_add] at hqr
    have hle := Finset.single_le_sum (f := fun g ↦ (σ g * g).eval r)
      (fun g' hg' ↦ by rw [eval_mul]; exact mul_nonneg (hnn _ (hσ g' hg')) (hr g' hg')) hg
    rw [eval_mul] at hle
    exact le_antisymm (by linarith) (mul_nonneg (hnn _ (hσ g hg)) (hr g hg))
  have hd_eq : (σ₀ + ∑ g ∈ G, σ g * g).derivative.eval r =
      ∑ g ∈ G, (σ g).eval r * g.derivative.eval r := by
    rw [derivative_add, eval_add, deriv_eq_zero_of_isSumSq_eval_eq_zero hσ₀ hσ₀_0, zero_add,
      derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [derivative_mul, eval_add, eval_mul, eval_mul]
    rcases (hr g hg).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, zero_add]
    · have hσg0 : (σ g).eval r = 0 := (mul_eq_zero.mp (hterm_0 g hg)).resolve_right hpos.ne'
      rw [hσg0, deriv_eq_zero_of_isSumSq_eval_eq_zero (hσ g hg) hσg0, zero_mul, zero_mul, add_zero]
  rw [hd_eq] at hq'r
  by_contra! hbad
  have hle0 : ∑ g ∈ G, (σ g).eval r * g.derivative.eval r ≤ 0 := Finset.sum_nonpos fun g hg ↦ by
    rcases (hr g hg).eq_or_lt with h0 | hpos
    · exact mul_nonpos_of_nonneg_of_nonpos (hnn _ (hσ g hg)) (hbad g hg h0.symm)
    · have hσg0 : (σ g).eval r = 0 := (mul_eq_zero.mp (hterm_0 g hg)).resolve_right hpos.ne'
      rw [hσg0, zero_mul]
  linarith

private lemma exists_endpoint_deriv_neg_of_mem_qm {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {G : Finset K[X]} {q : K[X]}
    (hq : q ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]))
    {r : K} (hr : r ∈ uniBasicClosedSet (G : Set K[X])) (hqr : q.eval r = 0)
    (hq'r : q.derivative.eval r < 0) :
    ∃ g ∈ G, g.eval r = 0 ∧ g.derivative.eval r < 0 := by
  obtain ⟨σ₀, σ, hσ₀, hσ, rfl⟩ := (mem_quadraticModuleClosure_finset_iff G q).mp hq
  have hnn : ∀ s : K[X], IsSumSq s → 0 ≤ s.eval r := fun s hs ↦
    eval_nonneg_of_mem_quadraticModuleClosure (G := ∅)
      ((AddSubmonoid.isQuadraticModule_quadraticModuleClosure ∅).mem_of_isSumSq hs) (by simp)
  have hσ₀_0 : σ₀.eval r = 0 := by
    rw [eval_add, eval_finsetSum] at hqr
    have hsum_nn : 0 ≤ ∑ g ∈ G, (σ g * g).eval r := Finset.sum_nonneg fun g hg ↦ by
      rw [eval_mul]; exact mul_nonneg (hnn _ (hσ g hg)) (hr g hg)
    linarith [hnn σ₀ hσ₀]
  have hterm_0 : ∀ g ∈ G, (σ g).eval r * g.eval r = 0 := fun g hg ↦ by
    rw [eval_add, eval_finsetSum, hσ₀_0, zero_add] at hqr
    have hle := Finset.single_le_sum (f := fun g ↦ (σ g * g).eval r)
      (fun g' hg' ↦ by rw [eval_mul]; exact mul_nonneg (hnn _ (hσ g' hg')) (hr g' hg')) hg
    rw [eval_mul] at hle
    exact le_antisymm (by linarith) (mul_nonneg (hnn _ (hσ g hg)) (hr g hg))
  have hd_eq : (σ₀ + ∑ g ∈ G, σ g * g).derivative.eval r =
      ∑ g ∈ G, (σ g).eval r * g.derivative.eval r := by
    rw [derivative_add, eval_add, deriv_eq_zero_of_isSumSq_eval_eq_zero hσ₀ hσ₀_0, zero_add,
      derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [derivative_mul, eval_add, eval_mul, eval_mul]
    rcases (hr g hg).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, zero_add]
    · have hσg0 : (σ g).eval r = 0 := (mul_eq_zero.mp (hterm_0 g hg)).resolve_right hpos.ne'
      rw [hσg0, deriv_eq_zero_of_isSumSq_eval_eq_zero (hσ g hg) hσg0, zero_mul, zero_mul, add_zero]
  rw [hd_eq] at hq'r
  by_contra! hbad
  have hge0 : 0 ≤ ∑ g ∈ G, (σ g).eval r * g.derivative.eval r := Finset.sum_nonneg fun g hg ↦ by
    rcases (hr g hg).eq_or_lt with h0 | hpos
    · exact mul_nonneg (hnn _ (hσ g hg)) (hbad g hg h0.symm)
    · have hσg0 : (σ g).eval r = 0 := (mul_eq_zero.mp (hterm_0 g hg)).resolve_right hpos.ne'
      rw [hσg0, zero_mul]
  linarith

/-- **Marshall (2005), Theorem 3.2** (`sec:cert-elem-ponats-2`, `main.tex:606-617`):
for any finite `G : Finset K[X]` over an Archimedean real closed field `K` whose basic closed set
`S = uniBasicClosedSet G = unionIcc a b` is an ordered interval family of `n` intervals,
`QM(G)` is saturated if and only if every left endpoint `a i` is a zero of some `g ∈ G` with
`0 < g'(a i)` and every right endpoint `b i` is a zero of some `g ∈ G` with `g'(b i) < 0`. -/
theorem marshall_isSaturated_iff_endpoint_derivative {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]}
    {n : ℕ} {a b : Fin n → K} (ho : IsOrderedIntervalFamily a b)
    (hS : uniBasicClosedSet (G : Set K[X]) = unionIcc a b) :
    IsSaturatedQuadraticModule (AddSubmonoid.quadraticModuleClosure (G : Set K[X])) ↔
      ∀ i : Fin n,
        (∃ g ∈ G, g.eval (a i) = 0 ∧ 0 < g.derivative.eval (a i)) ∧
        (∃ g ∈ G, g.eval (b i) = 0 ∧ g.derivative.eval (b i) < 0) := by
  have hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B := by
    rw [hS]; exact ho.bounded
  rw [marshall_isSaturated_iff_naturalGenerators_subset hbd]
  cases n with
  | zero =>
    rw [unionIcc_zero] at hS
    rw [hS, naturalGenerators_empty]
    simp only [Set.singleton_subset_iff, SetLike.mem_coe, Fin.forall_fin_zero, iff_true]
    exact neg_one_mem_quadraticModuleClosure_of_empty hS
  | succ m =>
    constructor
    · intro hnat i
      have ha_mem : a i ∈ uniBasicClosedSet (G : Set K[X]) :=
        hS ▸ mem_unionIcc_iff.mpr ⟨i, le_rfl, (isOrderedIntervalFamily_iff.mp ho).1 i⟩
      have hb_mem : b i ∈ uniBasicClosedSet (G : Set K[X]) :=
        hS ▸ mem_unionIcc_iff.mpr ⟨i, (isOrderedIntervalFamily_iff.mp ho).1 i, le_rfl⟩
      refine ⟨?_, ?_⟩
      · rcases eq_or_ne (i : ℕ) 0 with hi0 | hipos
        · obtain rfl : i = 0 := Fin.ext hi0
          have hmem : X - C (a 0) ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) :=
            hnat (hS ▸ (mem_naturalGenerators_unionIcc_iff ho).mpr (Or.inl rfl))
          exact exists_endpoint_deriv_pos_of_mem_qm hmem ha_mem (by simp) (by simp)
        · let ip : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
          let q : K[X] := (X - C (b ip)) * (X - C (a i))
          have hmem : q ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) := by
            refine hnat (hS ▸ (mem_naturalGenerators_unionIcc_iff ho).mpr
              (Or.inr (Or.inr ⟨(i : ℕ) - 1, by omega, ?_⟩)))
            have hfin : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin (m + 1)) = i :=
              Fin.ext (by simp; omega)
            dsimp [q, ip]; rw [hfin]
          have hlt : b ip < a i := (isOrderedIntervalFamily_iff.mp ho).2 ip i
            (Fin.lt_def.mpr (by dsimp [ip]; omega))
          have hq_eval : q.eval (a i) = 0 := by simp [q]
          have hq_deriv : 0 < q.derivative.eval (a i) := by
            simp only [q, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
              eval_add, eval_mul, eval_one, eval_sub, eval_X, eval_C, sub_self, one_mul]
            linarith
          exact exists_endpoint_deriv_pos_of_mem_qm hmem ha_mem hq_eval hq_deriv
      · rcases eq_or_ne (i : ℕ) m with him | hilt
        · obtain rfl : i = Fin.last m := Fin.ext him
          have hmem : -(X - C (b (Fin.last m))) ∈
              AddSubmonoid.quadraticModuleClosure (G : Set K[X]) :=
            hnat (hS ▸ (mem_naturalGenerators_unionIcc_iff ho).mpr (Or.inr (Or.inl rfl)))
          exact exists_endpoint_deriv_neg_of_mem_qm hmem hb_mem (by simp) (by simp)
        · have hi1 : (i : ℕ) + 1 < m + 1 := by omega
          let i1 : Fin (m + 1) := ⟨(i : ℕ) + 1, hi1⟩
          let q : K[X] := (X - C (b i)) * (X - C (a i1))
          have hmem : q ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) :=
            hnat (hS ▸ (mem_naturalGenerators_unionIcc_iff ho).mpr
              (Or.inr (Or.inr ⟨(i : ℕ), hi1, rfl⟩)))
          have hlt : b i < a i1 := (isOrderedIntervalFamily_iff.mp ho).2 i i1
            (Fin.lt_def.mpr (by dsimp [i1]; omega))
          have hq_eval : q.eval (b i) = 0 := by simp [q]
          have hq_deriv : q.derivative.eval (b i) < 0 := by
            simp only [q, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
              eval_add, eval_mul, eval_one, eval_sub, eval_X, eval_C, sub_self, one_mul,
              zero_mul]
            linarith
          exact exists_endpoint_deriv_neg_of_mem_qm hmem hb_mem hq_eval hq_deriv
    · intro hderiv q hq
      rw [hS, mem_naturalGenerators_unionIcc_iff ho] at hq
      have hL : X - C (a 0) ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) :=
        left_linear_naturalGenerator_mem hbd ho hS (hderiv 0).1
      have hR : -(X - C (b (Fin.last m))) ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) :=
        right_linear_naturalGenerator_mem hbd ho hS (hderiv (Fin.last m)).2
      rcases hq with rfl | rfl | ⟨i, hi, rfl⟩
      · exact hL
      · exact hR
      · exact gap_quadratic_naturalGenerator_mem hbd ho hS hi
          (hderiv ⟨i, by omega⟩).2 (hderiv ⟨i + 1, hi⟩).1 hL hR

/-- **End-to-end correctness of `algSaturatedCert`** (Sections 3 and 4.5,
`main.tex:606-630, 1590-1734`): if `G : Finset K[X]` has `S = uniBasicClosedSet G = unionIcc a b`
satisfying Marshall's endpoint-derivative condition, then every `f ∈ posSet S` belongs to `QM(G)`.
-/
theorem saturatedCert_mem {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [Archimedean K] {G : Finset K[X]} {n : ℕ} {a b : Fin n → K}
    (ho : IsOrderedIntervalFamily a b) (hS : uniBasicClosedSet (G : Set K[X]) = unionIcc a b)
    (hderiv : ∀ i : Fin n,
      (∃ g ∈ G, g.eval (a i) = 0 ∧ 0 < g.derivative.eval (a i)) ∧
      (∃ g ∈ G, g.eval (b i) = 0 ∧ g.derivative.eval (b i) < 0))
    {f : K[X]} (hf : f ∈ posSet (uniBasicClosedSet (G : Set K[X]))) :
    f ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) :=
  (isSaturatedQuadraticModule_quadraticModuleClosure_iff G).mp
    ((marshall_isSaturated_iff_endpoint_derivative ho hS).mpr hderiv) f hf

/-- Explicit finite-sum certificate form of `saturatedCert_mem`: every `f ∈ posSet S` decomposes
as `σ₀ + ∑ g ∈ G, σ g * g` with sums of squares `σ₀` and `σ g`. -/
theorem saturatedCert_exists_sum {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [Archimedean K] {G : Finset K[X]} {n : ℕ} {a b : Fin n → K}
    (ho : IsOrderedIntervalFamily a b) (hS : uniBasicClosedSet (G : Set K[X]) = unionIcc a b)
    (hderiv : ∀ i : Fin n,
      (∃ g ∈ G, g.eval (a i) = 0 ∧ 0 < g.derivative.eval (a i)) ∧
      (∃ g ∈ G, g.eval (b i) = 0 ∧ g.derivative.eval (b i) < 0))
    {f : K[X]} (hf : f ∈ posSet (uniBasicClosedSet (G : Set K[X]))) :
    ∃ (σ₀ : K[X]) (σ : K[X] → K[X]), IsSumSq σ₀ ∧ (∀ g ∈ G, IsSumSq (σ g)) ∧
      f = σ₀ + ∑ g ∈ G, σ g * g :=
  (mem_quadraticModuleClosure_finset_iff G f).mp (saturatedCert_mem ho hS hderiv hf)

end MarshallEndpointCondition

end Papers.arxiv_2605_18980
