module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Ramsès Talla Waffo, "Right edge rates
   of the zeros of $\widetildeΞ_n$ and $\widetildeΛ_n$", arXiv:2604.25970 (v1),
   https://arxiv.org/abs/2604.25970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25970.RescaledPolynomials
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Real-Rootedness and Canonical Zeros of $A_m, B_m, \widetilde{\Xi}_n, \widetilde{\Lambda}_n$

This module proves unconditionally by Rolle's theorem that:
1. For every $m \ge 1$, the type A Eulerian polynomial $A_m(x)$
   (`Polynomial.hirzebruchEulerianPoly ℝ m`) splits over $\mathbb{R}$ and has $m - 1$ simple
   strictly negative real roots.
2. For every $m \ge 0$, the type B Eulerian polynomial $B_m(x)$ (`typeBEulerianPoly ℝ m`)
   splits over $\mathbb{R}$ and has $m$ simple strictly negative real roots.
3. For every $n \ge 2$, the rescaled polynomials $\widetilde{\Xi}_n(x)$ and
   $\widetilde{\Lambda}_n(x)$ each have degree $n - 1$, split over $\mathbb{R}$, and have $n - 1$
   simple real roots contained in $(0, 1)$, ordered as
   $$
     0 < x^{(\Xi)}_{1,n} < \cdots < x^{(\Xi)}_{n-1,n} < 1, \qquad
     0 < x^{(\Lambda)}_{1,n} < \cdots < x^{(\Lambda)}_{n-1,n} < 1.
   $$

## Main declarations

* `Papers.arxiv_2604_25970.exists_strictMono_roots_hirzebruchEulerianPoly`: existence of $m - 1$
  strictly increasing negative roots of $A_m$ ($m \ge 1$).
* `Papers.arxiv_2604_25970.hirzebruchEulerianPoly_splits`: $A_m$ ($m \ge 1$) splits over
  $\mathbb{R}$ with exact root multiset.
* `Papers.arxiv_2604_25970.exists_strictMono_roots_typeBEulerianPoly`: existence of $m$ strictly
  increasing negative roots of $B_m$ ($m \ge 0$).
* `Papers.arxiv_2604_25970.typeBEulerianPoly_splits`: $B_m$ ($m \ge 0$) splits over $\mathbb{R}$
  with exact root multiset.
* `Papers.arxiv_2604_25970.xiTildeZero`, `Papers.arxiv_2604_25970.lambdaTildeZero`:
  canonical strictly increasing zeros of $\widetilde{\Xi}_n$ and $\widetilde{\Lambda}_n$ in
  $(0, 1)$ for $n \ge 2$.
* `Papers.arxiv_2604_25970.xiTildePoly_rootSet_eq`,
  `Papers.arxiv_2604_25970.lambdaTildePoly_rootSet_eq`: completeness of the zeros in $(0, 1)$
  (no other real or complex-real roots exist).

## Source correspondence

- `article5.tex` (`arXiv:2604.25970v1`):
  - Notation and Introduction (lines 30–34, 64): existence, simplicity, and ordering in $(0, 1)$
    of the zeros $0 < x^{(\Xi)}_{1,n} < \cdots < x^{(\Xi)}_{n-1,n} < 1$ and
    $0 < x^{(\Lambda)}_{1,n} < \cdots < x^{(\Lambda)}_{n-1,n} < 1$.
-/

public section

open scoped Polynomial Topology
open Filter

namespace Papers.arxiv_2604_25970

/-! ### General root-counting and palindromic symmetry helpers -/

section RootCounting

private lemma splits_and_roots_of_strictMono {d : ℕ} {P : ℝ[X]} (hdeg : P.natDegree = d)
    {r : Fin d → ℝ} (hmono : StrictMono r) (heval : ∀ i, P.eval (r i) = 0) :
    P.Splits ∧ P.roots = Finset.univ.val.map r := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hroots0 : P.roots = 0 := by
      rw [← Multiset.card_eq_zero]
      exact Nat.eq_zero_of_le_zero (hdeg ▸ Polynomial.card_roots' P)
    refine ⟨Polynomial.splits_iff_card_roots.mpr ?_, hroots0⟩
    rw [hroots0, Multiset.card_zero, hdeg]
  · have hPne : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    have hnodup : (Finset.univ.val.map r).Nodup :=
      Finset.univ.nodup.map hmono.injective
    have hsub : Finset.univ.val.map r ≤ P.roots := by
      rw [Multiset.le_iff_subset hnodup]
      intro x hx
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
      exact (Polynomial.mem_roots hPne).mpr (heval i)
    have hcard_le : P.roots.card ≤ (Finset.univ.val.map r).card := by
      rw [Multiset.card_map, Finset.card_val, Finset.card_fin, ← hdeg]
      exact Polynomial.card_roots' P
    have hroots : P.roots = Finset.univ.val.map r :=
      (Multiset.eq_of_le_of_card_le hsub hcard_le).symm
    refine ⟨Polynomial.splits_iff_card_roots.mpr ?_, hroots⟩
    rw [hroots, Multiset.card_map, Finset.card_val, Finset.card_fin, hdeg]

private lemma strictMono_eq_of_map_val_eq {d : ℕ} {r s : Fin d → ℝ}
    (hr : StrictMono r) (hs : StrictMono s)
    (hmap : Finset.univ.val.map r = Finset.univ.val.map s) :
    r = s := by
  have hmem_s : ∀ i : Fin d, ∃ j : Fin d, s j = r i := by
    intro i
    have hm : r i ∈ Finset.univ.val.map s := hmap ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
    exact ⟨j, hj⟩
  have hmem_r : ∀ i : Fin d, ∃ j : Fin d, r j = s i := by
    intro i
    have hm : s i ∈ Finset.univ.val.map r :=
      hmap.symm ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
    exact ⟨j, hj⟩
  have hpoint : ∀ m : ℕ, ∀ i : Fin d, i.val = m → r i = s i := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i him
      obtain ⟨j₁, hj₁⟩ := hmem_r i
      have hij₁ : i ≤ j₁ := by
        by_contra hnot
        push Not at hnot
        have heq := ih j₁.val (him ▸ hnot) j₁ rfl
        have hsinj : j₁ = i := hs.injective (heq.symm.trans hj₁)
        exact absurd hsinj (ne_of_lt hnot)
      obtain ⟨j₂, hj₂⟩ := hmem_s i
      have hij₂ : i ≤ j₂ := by
        by_contra hnot
        push Not at hnot
        have heq := ih j₂.val (him ▸ hnot) j₂ rfl
        have hrinj : j₂ = i := hr.injective (heq.trans hj₂)
        exact absurd hrinj (ne_of_lt hnot)
      exact le_antisymm (hj₁ ▸ hr.monotone hij₁) (hj₂ ▸ hs.monotone hij₂)
  ext i
  exact hpoint i.val i rfl

private lemma palindromic_root_inv_spec {d : ℕ} {P : ℝ[X]} (hdeg : P.natDegree = d)
    (hpal : ∀ u : ℝˣ, (u : ℝ) ^ d * P.eval ((u⁻¹ : ℝˣ) : ℝ) = P.eval (u : ℝ))
    {r : Fin d → ℝ} (hmono : StrictMono r) (hr_neg : ∀ i, r i < 0)
    (heval : ∀ i, P.eval (r i) = 0) (i : Fin d) :
    r i * r (Fin.rev i) = 1 := by
  let s : Fin d → ℝ := fun j ↦ (r (Fin.rev j))⁻¹
  have hs_mono : StrictMono s := by
    intro j₁ j₂ hj
    have hrev : Fin.rev j₂ < Fin.rev j₁ := Fin.rev_lt_rev.mpr hj
    have hrlt : r (Fin.rev j₂) < r (Fin.rev j₁) := hmono hrev
    exact (inv_lt_inv_of_neg (hr_neg (Fin.rev j₁)) (hr_neg (Fin.rev j₂))).mpr hrlt
  have hs_eval : ∀ j, P.eval (s j) = 0 := by
    intro j
    let u : ℝˣ := Units.mk0 (r (Fin.rev j)) (hr_neg (Fin.rev j)).ne
    have h := hpal u
    have hu : (u : ℝ) = r (Fin.rev j) := rfl
    have huinv : ((u⁻¹ : ℝˣ) : ℝ) = s j := by
      simp [u, s, Units.val_inv_eq_inv_val]
    rw [hu, huinv, heval (Fin.rev j), mul_eq_zero] at h
    rcases h with hpow | hres
    · exfalso
      exact pow_ne_zero d (hr_neg (Fin.rev j)).ne hpow
    · exact hres
  have h1 := (splits_and_roots_of_strictMono hdeg hmono heval).2
  have h2 := (splits_and_roots_of_strictMono hdeg hs_mono hs_eval).2
  have hrs : r = s := strictMono_eq_of_map_val_eq hmono hs_mono (h1.symm.trans h2)
  have hi : r i = (r (Fin.rev i))⁻¹ := congrFun hrs i
  rw [hi, inv_mul_cancel₀ (hr_neg (Fin.rev i)).ne]

end RootCounting

/-! ### Rolle's theorem induction for type A Eulerian polynomials -/

section TypeARealRoots

private noncomputable def mobiusTypeAPoly (k : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k + 1),
    Polynomial.C ((Polynomial.hirzebruchEulerianPoly ℝ (k + 1)).coeff j) *
      (-(1 - Polynomial.X)) ^ j * Polynomial.X ^ (k - j)

private noncomputable def rolleTypeAPoly (k : ℕ) : ℝ[X] :=
  -Polynomial.X * (1 - Polynomial.X) * mobiusTypeAPoly k

private lemma eval_rolleTypeAPoly_zero (k : ℕ) : (rolleTypeAPoly k).eval 0 = 0 := by
  simp [rolleTypeAPoly]

private lemma eval_rolleTypeAPoly_one (k : ℕ) : (rolleTypeAPoly k).eval 1 = 0 := by
  simp [rolleTypeAPoly]

private lemma eval_rolleTypeAPoly_of_ne_zero (k : ℕ) {u : ℝ} (hu : u ≠ 0) :
    (rolleTypeAPoly k).eval u =
      u ^ (k + 2) * (1 - u⁻¹) * (Polynomial.hirzebruchEulerianPoly ℝ (k + 1)).eval (1 - u⁻¹) := by
  have hdeg : (Polynomial.hirzebruchEulerianPoly ℝ (k + 1)).natDegree ≤ k := by
    simpa using Polynomial.natDegree_hirzebruchEulerianPoly_le ℝ (k + 1)
  rw [rolleTypeAPoly, mobiusTypeAPoly, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  change -u * (1 - Polynomial.eval u Polynomial.X) * (Polynomial.evalRingHom u)
    (∑ j ∈ Finset.range (k + 1),
      Polynomial.C ((Polynomial.hirzebruchEulerianPoly ℝ (k + 1)).coeff j) *
        (-(1 - Polynomial.X)) ^ j * Polynomial.X ^ (k - j)) = _
  rw [Polynomial.eval_X, map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
    Finset.mul_sum]
  have hpre : -u * (1 - u) = u ^ 2 * (1 - u⁻¹) := by
    field_simp [hu]
    ring
  rw [hpre, Finset.mul_sum (a := u ^ (k + 2) * (1 - u⁻¹)) (s := Finset.range k.succ)
    (f := fun j ↦ (Polynomial.hirzebruchEulerianPoly ℝ (k + 1)).coeff j * (1 - u⁻¹) ^ j)]
  refine Finset.sum_congr rfl fun (j : ℕ) hj ↦ ?_
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_C]
  have h1u : -(1 - u) = u * (1 - u⁻¹) := by
    field_simp [hu]
    ring
  rw [h1u, mul_pow]
  have hpow : u ^ (k + 2) = u ^ 2 * (u ^ j * u ^ (k - j)) := by
    have hexp : k + 2 = 2 + (j + (k - j)) := by omega
    rw [hexp, pow_add u 2, pow_add u j]
  rw [hpow]
  ring

private lemma hasDerivAt_rolleTypeAPoly (k : ℕ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (rolleTypeAPoly k).eval t)
      (u ^ (k + 1) * (Polynomial.hirzebruchEulerianPoly ℝ (k + 2)).eval (1 - u⁻¹)) u := by
  let f : ℝ → ℝ := fun t ↦ t ^ (k + 2) * (1 - t⁻¹)
  let g : ℝ → ℝ :=
    (fun x : ℝ ↦ (Polynomial.hirzebruchEulerianPoly ℝ (k + 1)).eval x) ∘ (fun t : ℝ ↦ 1 - t⁻¹)
  have hx : HasDerivAt (fun t : ℝ ↦ 1 - t⁻¹) (u ^ 2)⁻¹ u := by
    have hsub : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t⁻¹) (0 - -(u ^ 2)⁻¹) u :=
      (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_inv hu)
    simpa only [zero_sub, neg_neg] using hsub
  have hf : HasDerivAt f ((k + 2 : ℝ) * u ^ (k + 1) - (k + 1 : ℝ) * u ^ k) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (k + 2)) ((k + 2 : ℕ) * u ^ (k + 1)) u := by
      simpa using hasDerivAt_pow (k + 2) u
    convert h1.mul hx using 1
    push_cast
    field_simp [hu]
    ring
  have hg1 :
      HasDerivAt (fun x : ℝ ↦ (Polynomial.hirzebruchEulerianPoly ℝ (k + 1)).eval x)
        ((Polynomial.derivative (Polynomial.hirzebruchEulerianPoly ℝ (k + 1))).eval (1 - u⁻¹))
        (1 - u⁻¹) :=
    Polynomial.hasDerivAt (Polynomial.hirzebruchEulerianPoly ℝ (k + 1)) (1 - u⁻¹)
  have hg : HasDerivAt g
      ((Polynomial.derivative (Polynomial.hirzebruchEulerianPoly ℝ (k + 1))).eval (1 - u⁻¹) *
        (u ^ 2)⁻¹) u :=
    hg1.comp u hx
  have hfg : HasDerivAt (fun t ↦ f t * g t)
      (((k + 2 : ℝ) * u ^ (k + 1) - (k + 1 : ℝ) * u ^ k) * g u +
        f u * ((Polynomial.derivative (Polynomial.hirzebruchEulerianPoly ℝ (k + 1))).eval
          (1 - u⁻¹) * (u ^ 2)⁻¹)) u :=
    hf.mul hg
  have heq : (fun t : ℝ ↦ (rolleTypeAPoly k).eval t) =ᶠ[𝓝 u] (fun t ↦ f t * g t) := by
    filter_upwards [eventually_ne_nhds hu] with t ht
    exact eval_rolleTypeAPoly_of_ne_zero k ht
  refine (hfg.congr_of_eventuallyEq heq).congr_deriv ?_
  dsimp only [f, g, Function.comp_apply]
  rw [Polynomial.hirzebruchEulerianPoly_succ ℝ (by omega : 1 ≤ k + 1)]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_sub, Nat.cast_add, Nat.cast_one]
  set P := (Polynomial.hirzebruchEulerianPoly ℝ (k + 1)).eval (1 - u⁻¹)
  set P' := (Polynomial.derivative (Polynomial.hirzebruchEulerianPoly ℝ (k + 1))).eval (1 - u⁻¹)
  field_simp [hu]
  ring

/-- For every $k \in \mathbb{N}$, `Polynomial.hirzebruchEulerianPoly ℝ (k + 1)` has $k$ strictly
increasing negative real roots. -/
theorem exists_strictMono_roots_hirzebruchEulerianPoly (k : ℕ) :
    ∃ r : Fin k → ℝ, StrictMono r ∧ (∀ i, r i < 0) ∧
      ∀ i, (Polynomial.hirzebruchEulerianPoly ℝ (k + 1)).eval (r i) = 0 := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨r, hr_mono, hr_neg, hr_eval⟩ := ih
    let u : Fin (k + 2) → ℝ := fun j ↦
      if hj0 : j.val = 0 then 0
      else if hj1 : j.val = k + 1 then 1
      else (1 - r ⟨j.val - 1, by omega⟩)⁻¹
    have hu_mono : StrictMono u := by
      intro j₁ j₂ hj
      dsimp only [u]
      split_ifs with h10 h11 h20 h21 h20' h21'
      · omega
      · norm_num
      · exact inv_pos.mpr (by have := hr_neg ⟨j₂.val - 1, by omega⟩; linarith)
      · omega
      · omega
      · omega
      · omega
      · have hgt : 1 < 1 - r ⟨j₁.val - 1, by omega⟩ := by
          have := hr_neg ⟨j₁.val - 1, by omega⟩; linarith
        exact inv_lt_one_of_one_lt₀ hgt
      · have hidx : (⟨j₁.val - 1, by omega⟩ : Fin k) < ⟨j₂.val - 1, by omega⟩ := by
          simp only [Fin.lt_def]; omega
        have hrlt : r ⟨j₁.val - 1, by omega⟩ < r ⟨j₂.val - 1, by omega⟩ := hr_mono hidx
        have hpos1 : 0 < 1 - r ⟨j₁.val - 1, by omega⟩ := by
          have := hr_neg ⟨j₁.val - 1, by omega⟩; linarith
        have hpos2 : 0 < 1 - r ⟨j₂.val - 1, by omega⟩ := by
          have := hr_neg ⟨j₂.val - 1, by omega⟩; linarith
        exact (inv_lt_inv₀ hpos1 hpos2).mpr (sub_lt_sub_left hrlt 1)
    have hu_eval : ∀ j : Fin (k + 2), (rolleTypeAPoly k).eval (u j) = 0 := by
      intro j
      dsimp only [u]
      split_ifs with hj0 hj1
      · exact eval_rolleTypeAPoly_zero k
      · exact eval_rolleTypeAPoly_one k
      · have hpos : 0 < 1 - r ⟨j.val - 1, by omega⟩ := by
          have := hr_neg ⟨j.val - 1, by omega⟩; linarith
        rw [eval_rolleTypeAPoly_of_ne_zero k (inv_ne_zero hpos.ne'), inv_inv, sub_sub_cancel,
          hr_eval, mul_zero]
    have hstep : ∀ i : Fin (k + 1),
        ∃ c ∈ Set.Ioo (u i.castSucc) (u i.succ),
          (Polynomial.hirzebruchEulerianPoly ℝ (k + 2)).eval (1 - c⁻¹) = 0 := by
      intro i
      have hab : u i.castSucc < u i.succ := hu_mono Fin.castSucc_lt_succ
      have hcont : ContinuousOn (fun t : ℝ ↦ (rolleTypeAPoly k).eval t)
          (Set.Icc (u i.castSucc) (u i.succ)) :=
        (continuous_iff_continuousAt.mpr fun x ↦
          (Polynomial.hasDerivAt (rolleTypeAPoly k) x).continuousAt).continuousOn
      obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero hab hcont
        ((hu_eval i.castSucc).trans (hu_eval i.succ).symm)
      have hu0 : u 0 = 0 := by simp [u]
      have hu_last : u (Fin.last (k + 1)) = 1 := by simp [u]
      have hc0 : 0 < c := lt_of_le_of_lt (hu0 ▸ hu_mono.monotone (Fin.zero_le _)) hc.1
      have hc1 : c < 1 := lt_of_lt_of_le hc.2 (hu_last ▸ hu_mono.monotone (Fin.le_last _))
      have hd_eq : deriv (fun t : ℝ ↦ (rolleTypeAPoly k).eval t) c =
          c ^ (k + 1) * (Polynomial.hirzebruchEulerianPoly ℝ (k + 2)).eval (1 - c⁻¹) :=
        (hasDerivAt_rolleTypeAPoly k hc0.ne').deriv
      rw [hd_eq, mul_eq_zero] at hderiv
      rcases hderiv with hpow | hev
      · exfalso; exact pow_ne_zero (k + 1) hc0.ne' hpow
      · exact ⟨c, hc, hev⟩
    choose c hc_mem hc_eval using hstep
    refine ⟨fun i ↦ 1 - (c i)⁻¹, ?_, ?_, hc_eval⟩
    · intro i₁ i₂ hi
      have hc_lt : c i₁ < c i₂ := by
        have hle : i₁.succ ≤ i₂.castSucc := Fin.succ_le_castSucc_iff.mpr hi
        exact lt_of_lt_of_le (hc_mem i₁).2
          (le_trans (hu_mono.monotone hle) (hc_mem i₂).1.le)
      have hu0 : u 0 = 0 := by simp [u]
      have hc1_pos : 0 < c i₁ :=
        lt_of_le_of_lt (hu0 ▸ hu_mono.monotone (Fin.zero_le _)) (hc_mem i₁).1
      have hinv : (c i₂)⁻¹ < (c i₁)⁻¹ := inv_strictAnti₀ hc1_pos hc_lt
      linarith
    · intro i
      have hu0 : u 0 = 0 := by simp [u]
      have hu_last : u (Fin.last (k + 1)) = 1 := by simp [u]
      have hc0 : 0 < c i := lt_of_le_of_lt (hu0 ▸ hu_mono.monotone (Fin.zero_le _)) (hc_mem i).1
      have hc1 : c i < 1 := lt_of_lt_of_le (hc_mem i).2 (hu_last ▸ hu_mono.monotone (Fin.le_last _))
      have h1lt : 1 < (c i)⁻¹ := (one_lt_inv₀ hc0).mpr hc1
      linarith

/-- For every $m \ge 1$, `Polynomial.hirzebruchEulerianPoly ℝ m` splits over $\mathbb{R}$ and all
its roots are negative. -/
theorem hirzebruchEulerianPoly_splits {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.hirzebruchEulerianPoly ℝ m).Splits ∧
      ∀ z ∈ (Polynomial.hirzebruchEulerianPoly ℝ m).roots, z < 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨r, hmono, hr_neg, heval⟩ := exists_strictMono_roots_hirzebruchEulerianPoly k
  obtain ⟨hsplits, hroots⟩ :=
    splits_and_roots_of_strictMono (Polynomial.natDegree_hirzebruchEulerianPoly ℝ hm) hmono heval
  refine ⟨hsplits, fun z hz ↦ ?_⟩
  rw [hroots] at hz
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
  exact hr_neg i

end TypeARealRoots

/-! ### Rolle's theorem induction for type B Eulerian polynomials -/

section TypeBRealRoots

private noncomputable def rolleTypeBFun (m : ℕ) (v : ℝ) : ℝ :=
  v * (typeBEulerianPoly ℝ m).eval (-v ^ 2) / (1 + v ^ 2) ^ (m + 1)

private noncomputable def rolleTypeBInfFun (m : ℕ) (u : ℝ) : ℝ :=
  (u * ∑ j ∈ Finset.range (m + 1),
    (typeBEulerianPoly ℝ m).coeff j * (-1 : ℝ) ^ j * u ^ (2 * (m - j))) /
      (u ^ 2 + 1) ^ (m + 1)

private lemma rolleTypeBFun_zero (m : ℕ) : rolleTypeBFun m 0 = 0 := by
  simp [rolleTypeBFun]

private lemma rolleTypeBInfFun_zero (m : ℕ) : rolleTypeBInfFun m 0 = 0 := by
  simp [rolleTypeBInfFun]

private lemma continuous_rolleTypeBInfFun (m : ℕ) : Continuous (rolleTypeBInfFun m) := by
  have hsum :
      Continuous (fun u : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
        (typeBEulerianPoly ℝ m).coeff j * (-1 : ℝ) ^ j * u ^ (2 * (m - j))) := by
    classical
    induction Finset.range (m + 1) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_const.mul (continuous_pow _)).add ih
  unfold rolleTypeBInfFun
  refine Continuous.div (continuous_id.mul hsum) ?_ (fun u ↦ by positivity)
  exact ((continuous_pow 2).add continuous_const).pow _

private lemma rolleTypeBInfFun_eq_of_ne_zero (m : ℕ) {u : ℝ} (hu : u ≠ 0) :
    rolleTypeBInfFun m u = rolleTypeBFun m u⁻¹ := by
  rw [rolleTypeBInfFun, rolleTypeBFun,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_typeBEulerianPoly_le m))]
  have hden : (u ^ 2 + 1) ^ (m + 1) = (u ^ 2) ^ (m + 1) * (1 + u⁻¹ ^ 2) ^ (m + 1) := by
    have hbase : u ^ 2 + 1 = u ^ 2 * (1 + u⁻¹ ^ 2) := by
      field_simp [hu]
    rw [hbase, mul_pow]
  have hnum :
      u * ∑ j ∈ Finset.range (m + 1),
        (typeBEulerianPoly ℝ m).coeff j * (-1 : ℝ) ^ j * u ^ (2 * (m - j)) =
      (u ^ 2) ^ (m + 1) *
        (u⁻¹ * ∑ j ∈ Finset.range (m + 1),
          (typeBEulerianPoly ℝ m).coeff j * (-(u⁻¹ ^ 2)) ^ j) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun (j : ℕ) hj ↦ ?_
    have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hneg : (-(u⁻¹ ^ 2)) ^ j = (-1 : ℝ) ^ j * (u⁻¹) ^ (2 * j) := by
      have : -(u⁻¹ ^ 2) = (-1 : ℝ) * (u⁻¹) ^ 2 := by ring
      rw [this, mul_pow, ← pow_mul]
    rw [hneg]
    have hpow_u : (u ^ 2) ^ (m + 1) * (u⁻¹ * (u⁻¹) ^ (2 * j)) = u * u ^ (2 * (m - j)) := by
      rw [← pow_mul, ← pow_succ', inv_pow]
      have hexp : 2 * (m + 1) = (1 + 2 * (m - j)) + (2 * j + 1) := by omega
      rw [hexp, pow_add u (1 + 2 * (m - j)) (2 * j + 1), mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hu), mul_one, pow_add, pow_one]
    calc
      u * ((typeBEulerianPoly ℝ m).coeff j * (-1 : ℝ) ^ j * u ^ (2 * (m - j)))
        = (u * u ^ (2 * (m - j))) * ((typeBEulerianPoly ℝ m).coeff j * (-1 : ℝ) ^ j) := by ring
      _ = ((u ^ 2) ^ (m + 1) * (u⁻¹ * (u⁻¹) ^ (2 * j))) *
            ((typeBEulerianPoly ℝ m).coeff j * (-1 : ℝ) ^ j) := by rw [← hpow_u]
      _ = (u ^ 2) ^ (m + 1) * (u⁻¹ * ((typeBEulerianPoly ℝ m).coeff j *
            ((-1 : ℝ) ^ j * (u⁻¹) ^ (2 * j)))) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero 2 hu))]

private lemma hasDerivAt_rolleTypeBFun (m : ℕ) (v : ℝ) :
    HasDerivAt (rolleTypeBFun m)
      ((typeBEulerianPoly ℝ (m + 1)).eval (-v ^ 2) / (1 + v ^ 2) ^ (m + 2)) v := by
  have hx : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-2 * v) v := by
    convert (hasDerivAt_pow 2 v).neg using 1
    ring
  have hp :
      HasDerivAt (fun t : ℝ ↦ (typeBEulerianPoly ℝ m).eval (-t ^ 2))
        ((Polynomial.derivative (typeBEulerianPoly ℝ m)).eval (-v ^ 2) * (-2 * v)) v :=
    HasDerivAt.comp (h := fun t : ℝ ↦ -t ^ 2) v
      (Polynomial.hasDerivAt (typeBEulerianPoly ℝ m) (-v ^ 2)) hx
  have hN :
      HasDerivAt (fun t : ℝ ↦ t * (typeBEulerianPoly ℝ m).eval (-t ^ 2))
        (1 * (typeBEulerianPoly ℝ m).eval (-v ^ 2) +
          v * ((Polynomial.derivative (typeBEulerianPoly ℝ m)).eval (-v ^ 2) * (-2 * v))) v :=
    (hasDerivAt_id v).mul hp
  have h1v : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * v) v := by
    convert (hasDerivAt_const v (1 : ℝ)).add (hasDerivAt_pow 2 v) using 1
    ring
  have hD :
      HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (1 + v ^ 2) ^ m * (2 * v)) v :=
    HasDerivAt.comp (h := fun t : ℝ ↦ 1 + t ^ 2) v
      (hasDerivAt_pow (m + 1) (1 + v ^ 2)) h1v
  refine (hN.div hD (by positivity)).congr_deriv ?_
  rw [typeBEulerianPoly_succ]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  have htwo : Polynomial.eval (-v ^ 2) (2 : ℝ[X]) = (2 : ℝ) := by simp
  rw [htwo]
  set P := (typeBEulerianPoly ℝ m).eval (-v ^ 2)
  set P' := (Polynomial.derivative (typeBEulerianPoly ℝ m)).eval (-v ^ 2)
  have h1v_ne : (1 + v ^ 2 : ℝ) ≠ 0 := by positivity
  have hpow_m1 : (1 + v ^ 2) ^ (m + 1) = (1 + v ^ 2) ^ m * (1 + v ^ 2) := by ring
  have hpow_den : ((1 + v ^ 2) ^ (m + 1)) ^ 2 = (1 + v ^ 2) ^ m * (1 + v ^ 2) ^ (m + 2) := by
    ring
  rw [hpow_den, hpow_m1]
  field_simp [h1v_ne, pow_ne_zero m h1v_ne]
  ring

private lemma hasDerivAt_rolleTypeBInfFun_of_ne_zero (m : ℕ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (rolleTypeBInfFun m)
      (((typeBEulerianPoly ℝ (m + 1)).eval (-(u⁻¹) ^ 2) / (1 + (u⁻¹) ^ 2) ^ (m + 2)) *
        (-(u ^ 2)⁻¹)) u := by
  have heq : rolleTypeBInfFun m =ᶠ[𝓝 u] (fun t ↦ rolleTypeBFun m t⁻¹) := by
    filter_upwards [eventually_ne_nhds hu] with t ht
    exact rolleTypeBInfFun_eq_of_ne_zero m ht
  exact ((hasDerivAt_rolleTypeBFun m u⁻¹).comp u (hasDerivAt_inv hu)).congr_of_eventuallyEq heq

/-- For every $m \in \mathbb{N}$, `typeBEulerianPoly ℝ m` has $m$ strictly increasing negative
real roots. -/
theorem exists_strictMono_roots_typeBEulerianPoly (m : ℕ) :
    ∃ r : Fin m → ℝ, StrictMono r ∧ (∀ i, r i < 0) ∧
      ∀ i, (typeBEulerianPoly ℝ m).eval (r i) = 0 := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · refine ⟨fun _ ↦ (-1 : ℝ), fun i j hij ↦ absurd hij (by omega), fun _ ↦ by norm_num,
        fun _ ↦ ?_⟩
      simp [typeBEulerianPoly_one]
    obtain ⟨r, hr_mono, hr_neg, hr_eval⟩ := ih
    let w : Fin (m + 1) → ℝ := fun j ↦
      if hj : j.val = 0 then 0 else Real.sqrt (-r ⟨m - j.val, by omega⟩)
    have hw_mono : StrictMono w := by
      intro j₁ j₂ hj
      dsimp only [w]
      split_ifs with h10 h20 h20'
      · omega
      · exact Real.sqrt_pos.mpr (by have := hr_neg ⟨m - j₂.val, by omega⟩; linarith)
      · omega
      · have hidx : (⟨m - j₂.val, by omega⟩ : Fin m) < ⟨m - j₁.val, by omega⟩ := by
          simp only [Fin.lt_def]; omega
        have hrlt := hr_mono hidx
        have hpos : 0 < -r ⟨m - j₁.val, by omega⟩ := by
          have := hr_neg ⟨m - j₁.val, by omega⟩; linarith
        exact Real.sqrt_lt_sqrt hpos.le (by linarith)
    have hw_eval : ∀ j : Fin (m + 1), rolleTypeBFun m (w j) = 0 := by
      intro j
      dsimp only [w]
      split_ifs with hj0
      · exact rolleTypeBFun_zero m
      · have hpos : 0 ≤ -r ⟨m - j.val, by omega⟩ := by
          have := hr_neg ⟨m - j.val, by omega⟩; linarith
        simp only [rolleTypeBFun, Real.sq_sqrt hpos, neg_neg, hr_eval, mul_zero, zero_div]
    have hstep : ∀ i : Fin m,
        ∃ c ∈ Set.Ioo (w i.castSucc) (w i.succ),
          (typeBEulerianPoly ℝ (m + 1)).eval (-c ^ 2) = 0 := by
      intro i
      have hab : w i.castSucc < w i.succ := hw_mono Fin.castSucc_lt_succ
      have hcont : ContinuousOn (rolleTypeBFun m) (Set.Icc (w i.castSucc) (w i.succ)) :=
        (continuous_iff_continuousAt.mpr fun x ↦
          (hasDerivAt_rolleTypeBFun m x).continuousAt).continuousOn
      obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero hab hcont
        ((hw_eval i.castSucc).trans (hw_eval i.succ).symm)
      rw [(hasDerivAt_rolleTypeBFun m c).deriv, div_eq_zero_iff] at hderiv
      rcases hderiv with hev | hden
      · exact ⟨c, hc, hev⟩
      · exfalso
        exact (by positivity : (1 + c ^ 2) ^ (m + 2) ≠ 0) hden
    choose η hη_mem hη_eval using hstep
    have hw_last_pos : 0 < w (Fin.last m) := by
      have hw0 : w 0 = 0 := by simp [w]
      have h0_lt : (0 : Fin (m + 1)) < Fin.last m := by
        simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; exact hm_pos
      exact hw0 ▸ hw_mono h0_lt
    have hinf_end : rolleTypeBInfFun m (w (Fin.last m))⁻¹ = 0 := by
      rw [rolleTypeBInfFun_eq_of_ne_zero m (inv_ne_zero hw_last_pos.ne'), inv_inv, hw_eval]
    obtain ⟨c_inf, hc_inf_mem, hc_inf_deriv⟩ := exists_deriv_eq_zero
      (inv_pos.mpr hw_last_pos) (continuous_rolleTypeBInfFun m).continuousOn
      ((rolleTypeBInfFun_zero m).trans hinf_end.symm)
    have hc_inf_eval : (typeBEulerianPoly ℝ (m + 1)).eval (-(c_inf⁻¹) ^ 2) = 0 := by
      rw [(hasDerivAt_rolleTypeBInfFun_of_ne_zero m hc_inf_mem.1.ne').deriv, mul_eq_zero,
        div_eq_zero_iff] at hc_inf_deriv
      rcases hc_inf_deriv with (hev | hden) | hfac
      · exact hev
      · exfalso; exact (by positivity : (1 + (c_inf⁻¹) ^ 2) ^ (m + 2) ≠ 0) hden
      · exfalso; exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hc_inf_mem.1.ne')) hfac
    have hc_inf_gt : w (Fin.last m) < c_inf⁻¹ := by
      have h1 := (lt_inv_comm₀ hc_inf_mem.1 hw_last_pos).mp hc_inf_mem.2
      exact h1
    let posRoots : Fin (m + 1) → ℝ := fun k ↦
      if hk : k.val < m then η ⟨k.val, hk⟩ else c_inf⁻¹
    have hpos_pos : ∀ k, 0 < posRoots k := by
      intro k
      dsimp only [posRoots]
      split_ifs with hk
      · have hw0 : w 0 = 0 := by simp [w]
        exact lt_of_le_of_lt (hw0 ▸ hw_mono.monotone (Fin.zero_le _)) (hη_mem ⟨k.val, hk⟩).1
      · exact inv_pos.mpr hc_inf_mem.1
    have hpos_mono : StrictMono posRoots := by
      intro k₁ k₂ hk
      dsimp only [posRoots]
      split_ifs with h1 h2 h2'
      · have hidx : (⟨k₁.val, h1⟩ : Fin m) < ⟨k₂.val, h2⟩ := by simp only [Fin.lt_def]; exact hk
        have hle : (⟨k₁.val, h1⟩ : Fin m).succ ≤ (⟨k₂.val, h2⟩ : Fin m).castSucc :=
          Fin.succ_le_castSucc_iff.mpr hidx
        exact lt_of_lt_of_le (hη_mem ⟨k₁.val, h1⟩).2
          (le_trans (hw_mono.monotone hle) (hη_mem ⟨k₂.val, h2⟩).1.le)
      · have hle : (⟨k₁.val, h1⟩ : Fin m).succ ≤ Fin.last m := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_last]; omega
        exact lt_trans (lt_of_lt_of_le (hη_mem ⟨k₁.val, h1⟩).2 (hw_mono.monotone hle)) hc_inf_gt
      · omega
      · omega
    refine ⟨fun k ↦ -(posRoots (Fin.rev k)) ^ 2, ?_, ?_, ?_⟩
    · intro k₁ k₂ hk
      have hrev : Fin.rev k₂ < Fin.rev k₁ := Fin.rev_lt_rev.mpr hk
      have hp_lt := hpos_mono hrev
      have hp_pos := hpos_pos (Fin.rev k₂)
      have hsq : posRoots (Fin.rev k₂) ^ 2 < posRoots (Fin.rev k₁) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos hp_pos, abs_of_pos (lt_trans hp_pos hp_lt)]; exact hp_lt)
      linarith
    · intro k
      have := sq_pos_of_pos (hpos_pos (Fin.rev k))
      linarith
    · intro k
      dsimp only [posRoots]
      split_ifs with hk
      · exact hη_eval ⟨(Fin.rev k).val, hk⟩
      · exact hc_inf_eval

/-- For every $m \in \mathbb{N}$, `typeBEulerianPoly ℝ m` splits over $\mathbb{R}$ and all its
roots are negative. -/
theorem typeBEulerianPoly_splits (m : ℕ) :
    (typeBEulerianPoly ℝ m).Splits ∧ ∀ z ∈ (typeBEulerianPoly ℝ m).roots, z < 0 := by
  obtain ⟨r, hmono, hr_neg, heval⟩ := exists_strictMono_roots_typeBEulerianPoly m
  obtain ⟨hsplits, hroots⟩ :=
    splits_and_roots_of_strictMono (natDegree_typeBEulerianPoly m) hmono heval
  refine ⟨hsplits, fun z hz ↦ ?_⟩
  rw [hroots] at hz
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
  exact hr_neg i

end TypeBRealRoots

/-! ### Canonical ordered zeros of $\widetilde{\Xi}_n$ and $\widetilde{\Lambda}_n$ in $(0, 1)$ -/

section CanonicalZeros

/-- Canonical strictly increasing family of negative roots $z^{(B)}_0 < \cdots < z^{(B)}_{2n-2} < 0$
of $B_{2n-1}$ for $n \ge 1$ (`Fin.elim0` at $n = 0$). -/
noncomputable def typeBNegRoot (n : ℕ) (i : Fin (2 * n - 1)) : ℝ :=
  if hn : 1 ≤ n then
    Classical.choose (exists_strictMono_roots_typeBEulerianPoly (2 * n - 1)) i
  else
    Fin.elim0 (Fin.cast (by omega) i)

/-- Strict monotonicity of `typeBNegRoot n`. -/
theorem strictMono_typeBNegRoot (n : ℕ) : StrictMono (typeBNegRoot n) := by
  intro i j hij
  dsimp only [typeBNegRoot]
  split_ifs with hn
  · exact (Classical.choose_spec (exists_strictMono_roots_typeBEulerianPoly (2 * n - 1))).1 hij
  · exact Fin.elim0 (Fin.cast (by omega) i)

/-- Every `typeBNegRoot n i` is strictly negative. -/
theorem typeBNegRoot_neg (n : ℕ) (i : Fin (2 * n - 1)) : typeBNegRoot n i < 0 := by
  dsimp only [typeBNegRoot]
  split_ifs with hn
  · exact (Classical.choose_spec (exists_strictMono_roots_typeBEulerianPoly (2 * n - 1))).2.1 i
  · exact Fin.elim0 (Fin.cast (by omega) i)

/-- Every `typeBNegRoot n i` is a root of $B_{2n-1}$. -/
theorem eval_typeBEulerianPoly_typeBNegRoot {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n - 1)) :
    (typeBEulerianPoly ℝ (2 * n - 1)).eval (typeBNegRoot n i) = 0 := by
  dsimp only [typeBNegRoot]
  rw [dite_eq_left hn]
  exact (Classical.choose_spec (exists_strictMono_roots_typeBEulerianPoly (2 * n - 1))).2.2 i

/-- Palindromic root pairing $z^{(B)}_i \cdot z^{(B)}_{2n - 2 - i} = 1$ for $n \ge 1$. -/
theorem typeBNegRoot_mul_rev {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n - 1)) :
    typeBNegRoot n i * typeBNegRoot n (Fin.rev i) = 1 :=
  palindromic_root_inv_spec (natDegree_typeBEulerianPoly (2 * n - 1))
    (pow_mul_eval_unit_inv_typeBEulerianPoly (2 * n - 1))
    (strictMono_typeBNegRoot n) (typeBNegRoot_neg n)
    (eval_typeBEulerianPoly_typeBNegRoot hn) i

/-- Canonical strictly increasing family of negative roots $z^{(A)}_0 < \cdots < z^{(A)}_{2n-2} < 0$
of $A_{2n}$ for $n \ge 1$ (`Fin.elim0` at $n = 0$). -/
noncomputable def typeANegRoot (n : ℕ) (i : Fin (2 * n - 1)) : ℝ :=
  if hn : 1 ≤ n then
    Classical.choose (exists_strictMono_roots_hirzebruchEulerianPoly (2 * n - 1)) i
  else
    Fin.elim0 (Fin.cast (by omega) i)

/-- Strict monotonicity of `typeANegRoot n`. -/
theorem strictMono_typeANegRoot (n : ℕ) : StrictMono (typeANegRoot n) := by
  intro i j hij
  dsimp only [typeANegRoot]
  split_ifs with hn
  · exact (Classical.choose_spec (exists_strictMono_roots_hirzebruchEulerianPoly (2 * n - 1))).1 hij
  · exact Fin.elim0 (Fin.cast (by omega) i)

/-- Every `typeANegRoot n i` is strictly negative. -/
theorem typeANegRoot_neg (n : ℕ) (i : Fin (2 * n - 1)) : typeANegRoot n i < 0 := by
  dsimp only [typeANegRoot]
  split_ifs with hn
  · exact (Classical.choose_spec
      (exists_strictMono_roots_hirzebruchEulerianPoly (2 * n - 1))).2.1 i
  · exact Fin.elim0 (Fin.cast (by omega) i)

/-- Every `typeANegRoot n i` is a root of $A_{2n}$. -/
theorem eval_hirzebruchEulerianPoly_typeANegRoot {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n - 1)) :
    (Polynomial.hirzebruchEulerianPoly ℝ (2 * n)).eval (typeANegRoot n i) = 0 := by
  have h := (Classical.choose_spec
    (exists_strictMono_roots_hirzebruchEulerianPoly (2 * n - 1))).2.2 i
  dsimp only [typeANegRoot]
  rw [dite_eq_left hn]
  have hpoly : Polynomial.hirzebruchEulerianPoly ℝ (2 * n) =
      Polynomial.hirzebruchEulerianPoly ℝ (2 * n - 1 + 1) := by
    congr 1; omega
  rw [hpoly]
  exact h

/-- Palindromic root pairing $z^{(A)}_i \cdot z^{(A)}_{2n - 2 - i} = 1$ for $n \ge 1$. -/
theorem typeANegRoot_mul_rev {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n - 1)) :
    typeANegRoot n i * typeANegRoot n (Fin.rev i) = 1 := by
  have h2n : 1 ≤ 2 * n := by omega
  refine palindromic_root_inv_spec ?_ ?_
    (strictMono_typeANegRoot n) (typeANegRoot_neg n)
    (eval_hirzebruchEulerianPoly_typeANegRoot hn) i
  · rw [Polynomial.natDegree_hirzebruchEulerianPoly ℝ h2n]
  · intro u
    have h := Polynomial.pow_mul_eval_unit_inv_hirzebruchEulerianPoly ℝ h2n u
    convert h using 2

/-- The canonical ordered zeros $0 < x^{(\Xi)}_{1,n} < \cdots < x^{(\Xi)}_{n-1,n} < 1$ of
$\widetilde{\Xi}_n$ for $n \ge 2$ (`Fin.elim0` for $n < 2$). -/
noncomputable def xiTildeZero (n : ℕ) (k : Fin (n - 1)) : ℝ :=
  if hn : 2 ≤ n then
    invMobiusTransform (-typeBNegRoot n ⟨n + k.val, by omega⟩)
  else
    Fin.elim0 (Fin.cast (by omega) k)

/-- The canonical ordered zeros $0 < x^{(\Lambda)}_{1,n} < \cdots < x^{(\Lambda)}_{n-1,n} < 1$ of
$\widetilde{\Lambda}_n$ for $n \ge 2$ (`Fin.elim0` for $n < 2$). -/
noncomputable def lambdaTildeZero (n : ℕ) (k : Fin (n - 1)) : ℝ :=
  if hn : 2 ≤ n then
    invMobiusTransform (-typeANegRoot n ⟨n + k.val, by omega⟩)
  else
    Fin.elim0 (Fin.cast (by omega) k)

/-- Definitional formula for `xiTildeZero n k` when $n \ge 2$. -/
theorem xiTildeZero_of_two_le {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) :
    xiTildeZero n k = invMobiusTransform (-typeBNegRoot n ⟨n + k.val, by omega⟩) :=
  dite_eq_left hn

/-- Definitional formula for `lambdaTildeZero n k` when $n \ge 2$. -/
theorem lambdaTildeZero_of_two_le {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) :
    lambdaTildeZero n k = invMobiusTransform (-typeANegRoot n ⟨n + k.val, by omega⟩) :=
  dite_eq_left hn

private lemma middle_root_eq_neg_one {n : ℕ} (hn : 2 ≤ n) {r : Fin (2 * n - 1) → ℝ}
    (hr_neg : ∀ i, r i < 0) (hmul : ∀ i, r i * r (Fin.rev i) = 1) :
    r ⟨n - 1, by omega⟩ = -1 := by
  let mid : Fin (2 * n - 1) := ⟨n - 1, by omega⟩
  have hrev : Fin.rev mid = mid := by
    ext
    simp [mid, Fin.val_rev]
    omega
  have hsq : r mid ^ 2 = 1 := by
    have := hmul mid
    rw [hrev, ← sq] at this
    exact this
  have hneg : r mid < 0 := hr_neg mid
  nlinarith

private lemma upper_root_neg_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {r : Fin (2 * n - 1) → ℝ}
    (hmono : StrictMono r) (hr_neg : ∀ i, r i < 0)
    (hmul : ∀ i, r i * r (Fin.rev i) = 1) (k : Fin (n - 1)) :
    -r ⟨n + k.val, by omega⟩ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmid := middle_root_eq_neg_one hn hr_neg hmul
  have hlt_mid : (⟨n - 1, by omega⟩ : Fin (2 * n - 1)) < ⟨n + k.val, by omega⟩ := by
    simp only [Fin.lt_def]; omega
  have hgt : -1 < r ⟨n + k.val, by omega⟩ := hmid ▸ hmono hlt_mid
  have hlt0 : r ⟨n + k.val, by omega⟩ < 0 := hr_neg _
  exact ⟨by linarith, by linarith⟩

/-- Strict monotonicity $x^{(\Xi)}_{1,n} < \cdots < x^{(\Xi)}_{n-1,n}$ of the zeros of
$\widetilde{\Xi}_n$. -/
theorem strictMono_xiTildeZero (n : ℕ) : StrictMono (xiTildeZero n) := by
  intro k₁ k₂ hk
  dsimp only [xiTildeZero]
  split_ifs with hn
  · have ha₁ := upper_root_neg_mem_Ioo hn (strictMono_typeBNegRoot n) (typeBNegRoot_neg n)
      (typeBNegRoot_mul_rev (by omega)) k₁
    have ha₂ := upper_root_neg_mem_Ioo hn (strictMono_typeBNegRoot n) (typeBNegRoot_neg n)
      (typeBNegRoot_mul_rev (by omega)) k₂
    have hidx : (⟨n + k₁.val, by omega⟩ : Fin (2 * n - 1)) < ⟨n + k₂.val, by omega⟩ := by
      simp only [Fin.lt_def]; omega
    have ha_lt : -typeBNegRoot n ⟨n + k₂.val, by omega⟩ <
        -typeBNegRoot n ⟨n + k₁.val, by omega⟩ := by
      have := strictMono_typeBNegRoot n hidx
      linarith
    have hx₁ := invMobiusTransform_mem_Ioo ha₁.1 ha₁.2.ne
    have hx₂ := invMobiusTransform_mem_Ioo ha₂.1 ha₂.2.ne
    by_contra hnot
    push Not at hnot
    rcases eq_or_lt_of_le hnot with heq | hgt
    · have hmob := congrArg mobiusTransform heq
      rw [mobiusTransform_invMobiusTransform ha₂.1 ha₂.2,
        mobiusTransform_invMobiusTransform ha₁.1 ha₁.2] at hmob
      linarith
    · have hmob := strictMonoOn_mobiusTransform hx₂ hx₁ hgt
      rw [mobiusTransform_invMobiusTransform ha₂.1 ha₂.2,
        mobiusTransform_invMobiusTransform ha₁.1 ha₁.2] at hmob
      linarith
  · exact Fin.elim0 (Fin.cast (by omega) k₁)

/-- Strict monotonicity $x^{(\Lambda)}_{1,n} < \cdots < x^{(\Lambda)}_{n-1,n}$ of the zeros of
$\widetilde{\Lambda}_n$. -/
theorem strictMono_lambdaTildeZero (n : ℕ) : StrictMono (lambdaTildeZero n) := by
  intro k₁ k₂ hk
  dsimp only [lambdaTildeZero]
  split_ifs with hn
  · have ha₁ := upper_root_neg_mem_Ioo hn (strictMono_typeANegRoot n) (typeANegRoot_neg n)
      (typeANegRoot_mul_rev (by omega)) k₁
    have ha₂ := upper_root_neg_mem_Ioo hn (strictMono_typeANegRoot n) (typeANegRoot_neg n)
      (typeANegRoot_mul_rev (by omega)) k₂
    have hidx : (⟨n + k₁.val, by omega⟩ : Fin (2 * n - 1)) < ⟨n + k₂.val, by omega⟩ := by
      simp only [Fin.lt_def]; omega
    have ha_lt : -typeANegRoot n ⟨n + k₂.val, by omega⟩ <
        -typeANegRoot n ⟨n + k₁.val, by omega⟩ := by
      have := strictMono_typeANegRoot n hidx
      linarith
    have hx₁ := invMobiusTransform_mem_Ioo ha₁.1 ha₁.2.ne
    have hx₂ := invMobiusTransform_mem_Ioo ha₂.1 ha₂.2.ne
    by_contra hnot
    push Not at hnot
    rcases eq_or_lt_of_le hnot with heq | hgt
    · have hmob := congrArg mobiusTransform heq
      rw [mobiusTransform_invMobiusTransform ha₂.1 ha₂.2,
        mobiusTransform_invMobiusTransform ha₁.1 ha₁.2] at hmob
      linarith
    · have hmob := strictMonoOn_mobiusTransform hx₂ hx₁ hgt
      rw [mobiusTransform_invMobiusTransform ha₂.1 ha₂.2,
        mobiusTransform_invMobiusTransform ha₁.1 ha₁.2] at hmob
      linarith
  · exact Fin.elim0 (Fin.cast (by omega) k₁)

/-- Every canonical zero `xiTildeZero n k` lies in $(0, 1)$ and satisfies
$\widetilde{\Xi}_n(x^{(\Xi)}_{k,n}) = 0$. -/
theorem xiTildeZero_spec {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) :
    xiTildeZero n k ∈ Set.Ioo (0 : ℝ) 1 ∧ (xiTildePoly n).eval (xiTildeZero n k) = 0 := by
  have ha := upper_root_neg_mem_Ioo hn (strictMono_typeBNegRoot n) (typeBNegRoot_neg n)
    (typeBNegRoot_mul_rev (by omega)) k
  have hx := invMobiusTransform_mem_Ioo ha.1 ha.2.ne
  have heq : xiTildeZero n k = invMobiusTransform (-typeBNegRoot n ⟨n + k.val, by omega⟩) := by
    simp [xiTildeZero, hn]
  rw [heq]
  refine ⟨hx, ?_⟩
  rw [xiTildePoly_eval_eq_zero_iff (by omega) hx.1 hx.2,
    mobiusTransform_invMobiusTransform ha.1 ha.2, neg_neg]
  exact eval_typeBEulerianPoly_typeBNegRoot (by omega) _

/-- Every canonical zero `lambdaTildeZero n k` lies in $(0, 1)$ and satisfies
$\widetilde{\Lambda}_n(x^{(\Lambda)}_{k,n}) = 0$. -/
theorem lambdaTildeZero_spec {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) :
    lambdaTildeZero n k ∈ Set.Ioo (0 : ℝ) 1 ∧
      (lambdaTildePoly n).eval (lambdaTildeZero n k) = 0 := by
  have ha := upper_root_neg_mem_Ioo hn (strictMono_typeANegRoot n) (typeANegRoot_neg n)
    (typeANegRoot_mul_rev (by omega)) k
  have hx := invMobiusTransform_mem_Ioo ha.1 ha.2.ne
  have heq : lambdaTildeZero n k = invMobiusTransform (-typeANegRoot n ⟨n + k.val, by omega⟩) := by
    simp [lambdaTildeZero, hn]
  rw [heq]
  refine ⟨hx, ?_⟩
  rw [lambdaTildePoly_eval_eq_zero_iff (by omega) hx.1 hx.2,
    mobiusTransform_invMobiusTransform ha.1 ha.2, neg_neg]
  exact eval_hirzebruchEulerianPoly_typeANegRoot (by omega) _

private lemma int_poly_eval_neg_half_ne_zero {Q : ℤ[X]} {d : ℕ} (hd : 1 ≤ d)
    (hdeg : Q.natDegree ≤ d) (hQ0 : Q.coeff 0 = 1) (hQd : Q.coeff d = 1) :
    (Q.map (Int.castRingHom ℝ)).eval (-1 / 2 : ℝ) ≠ 0 := by
  intro hev
  have hmul :
      ((2 : ℝ) ^ d) * (Q.map (Int.castRingHom ℝ)).eval (-1 / 2 : ℝ) =
        (((2 : ℤ) ^ d +
            ∑ k ∈ Finset.Icc 1 d, Q.coeff k * (-1 : ℤ) ^ k * (2 : ℤ) ^ (d - k) : ℤ) : ℝ) := by
    rw [Polynomial.eval_map,
      Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℝ) (Nat.lt_succ_of_le hdeg),
      Finset.mul_sum, Finset.sum_range_succ']
    simp only [hQ0, map_one, Int.coe_castRingHom, Int.cast_one, pow_zero, mul_one, Int.cast_add,
      Int.cast_pow, Int.cast_ofNat, Int.cast_sum, Int.cast_mul, Int.cast_neg]
    rw [add_comm]
    congr 1
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (f := fun k ↦
      (2 : ℝ) ^ d * ((Q.coeff k : ℝ) * (-1 / 2 : ℝ) ^ k)) 0 d 1]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.le_of_lt_succ (Finset.mem_Ico.mp hk).2
    have hpow : (2 : ℝ) ^ d * (-1 / 2 : ℝ) ^ k =
        (-1 : ℝ) ^ k * (2 : ℝ) ^ (d - k) := by
      have h1 : (-1 / 2 : ℝ) = (-1 : ℝ) * (2 : ℝ)⁻¹ := by ring
      rw [h1, mul_pow, inv_pow, ← div_eq_mul_inv, ← mul_div_assoc, mul_comm ((2 : ℝ) ^ d),
        mul_div_assoc, ← zpow_natCast (2 : ℝ) d, ← zpow_natCast (2 : ℝ) k,
        ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_natCast (2 : ℝ) (d - k)]
      have hexp : (d : ℤ) - (k : ℤ) = ((d - k : ℕ) : ℤ) := by omega
      rw [hexp]
    calc
      (2 : ℝ) ^ d * ((Q.coeff k : ℝ) * (-1 / 2 : ℝ) ^ k)
        = (Q.coeff k : ℝ) * ((2 : ℝ) ^ d * (-1 / 2 : ℝ) ^ k) := by ring
      _ = (Q.coeff k : ℝ) * ((-1 : ℝ) ^ k * (2 : ℝ) ^ (d - k)) := by
          rw [hpow]
      _ = (Q.coeff k : ℝ) * (-1 : ℝ) ^ k * (2 : ℝ) ^ (d - k) := by ring
  rw [hev, mul_zero] at hmul
  have hint :
      (2 : ℤ) ^ d + ∑ k ∈ Finset.Icc 1 d, Q.coeff k * (-1 : ℤ) ^ k * (2 : ℤ) ^ (d - k) = 0 :=
    Int.cast_eq_zero.mp hmul.symm
  have hsplit :
      ∑ k ∈ Finset.Icc 1 d, Q.coeff k * (-1 : ℤ) ^ k * (2 : ℤ) ^ (d - k) =
        (∑ k ∈ Finset.Ico 1 d, Q.coeff k * (-1 : ℤ) ^ k * (2 : ℤ) ^ (d - k)) +
          (-1 : ℤ) ^ d := by
    change ∑ k ∈ Finset.Ico 1 (d + 1), Q.coeff k * (-1 : ℤ) ^ k * (2 : ℤ) ^ (d - k) = _
    rw [Finset.sum_Ico_succ_top hd]
    simp [hQd]
  have hdvd_pow : (2 : ℤ) ∣ (2 : ℤ) ^ d := dvd_pow_self 2 (by omega)
  have hdvd_sum :
      (2 : ℤ) ∣ ∑ k ∈ Finset.Ico 1 d, Q.coeff k * (-1 : ℤ) ^ k * (2 : ℤ) ^ (d - k) := by
    refine Finset.dvd_sum fun k hk ↦ ?_
    have hkd : k < d := (Finset.mem_Ico.mp hk).2
    exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
  have hdvd_neg : (2 : ℤ) ∣ (-1 : ℤ) ^ d := by
    have htot := dvd_add hdvd_pow hdvd_sum
    have heq :
        (2 : ℤ) ^ d + ∑ k ∈ Finset.Ico 1 d, Q.coeff k * (-1 : ℤ) ^ k * (2 : ℤ) ^ (d - k) =
          -((-1 : ℤ) ^ d) := by
      linarith [hint, hsplit]
    rw [heq, dvd_neg] at htot
    exact htot
  have hnot_dvd : ¬ ((2 : ℤ) ∣ (-1 : ℤ) ^ d) := by
    rcases Nat.even_or_odd d with hev_d | hodd_d
    · rw [hev_d.neg_one_pow]; norm_num
    · rw [hodd_d.neg_one_pow]; norm_num
  exact hnot_dvd hdvd_neg

/-- For $n \ge 2$, $\widetilde{\Xi}_n$ has exact degree $n - 1$, splits over $\mathbb{R}$, and
its roots in $\mathbb{R}$ are precisely `xiTildeZero n k` ($k \in \mathrm{Fin}(n - 1)$). -/
theorem xiTildePoly_splits_and_roots {n : ℕ} (hn : 2 ≤ n) :
    (xiTildePoly n).natDegree = n - 1 ∧
      (xiTildePoly n).Splits ∧
      (xiTildePoly n).roots = Finset.univ.val.map (xiTildeZero n) := by
  have hdeg_le : (xiTildePoly n).natDegree ≤ n - 1 :=
    natDegree_xiTildePoly_le (by omega : 1 ≤ n)
  have hne : xiTildePoly n ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (1 / 9 : ℝ)) h0
    rw [Polynomial.eval_zero, xiTildePoly_eval_eq_zero_iff (by omega) (by norm_num) (by norm_num)]
      at hev
    have hmob : mobiusTransform (1 / 9 : ℝ) = -1 / 2 := by
      rw [mobiusTransform_def]
      have hsq : Real.sqrt (1 / 9 : ℝ) = 1 / 3 := by
        rw [show (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]
      norm_num
    rw [hmob] at hev
    have hmap : typeBEulerianPoly ℝ (2 * n - 1) =
        (typeBEulerianPoly ℤ (2 * n - 1)).map (Int.castRingHom ℝ) :=
      (map_typeBEulerianPoly (Int.castRingHom ℝ) (2 * n - 1)).symm
    rw [hmap] at hev
    exact int_poly_eval_neg_half_ne_zero (by omega) (natDegree_typeBEulerianPoly_le (2 * n - 1))
      (coeff_zero_typeBEulerianPoly (2 * n - 1)) (coeff_self_typeBEulerianPoly (2 * n - 1)) hev
  have hdeg : (xiTildePoly n).natDegree = n - 1 := by
    refine le_antisymm hdeg_le ?_
    have hcard : (Finset.univ.val.map (xiTildeZero n)).card ≤ (xiTildePoly n).roots.card := by
      have hnodup : (Finset.univ.val.map (xiTildeZero n)).Nodup :=
        Finset.univ.nodup.map (strictMono_xiTildeZero n).injective
      refine Multiset.card_le_card ((Multiset.le_iff_subset hnodup).mpr ?_)
      intro x hx
      obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hx
      exact (Polynomial.mem_roots hne).mpr (xiTildeZero_spec hn k).2
    rw [Multiset.card_map, Finset.card_val, Finset.card_fin] at hcard
    exact le_trans hcard (Polynomial.card_roots' (xiTildePoly n))
  obtain ⟨hsplits, hroots⟩ :=
    splits_and_roots_of_strictMono hdeg (strictMono_xiTildeZero n)
      (fun k ↦ (xiTildeZero_spec hn k).2)
  exact ⟨hdeg, hsplits, hroots⟩

/-- For $n \ge 2$, $\widetilde{\Lambda}_n$ has exact degree $n - 1$, splits over $\mathbb{R}$, and
its roots in $\mathbb{R}$ are precisely `lambdaTildeZero n k` ($k \in \mathrm{Fin}(n - 1)$). -/
theorem lambdaTildePoly_splits_and_roots {n : ℕ} (hn : 2 ≤ n) :
    (lambdaTildePoly n).natDegree = n - 1 ∧
      (lambdaTildePoly n).Splits ∧
      (lambdaTildePoly n).roots = Finset.univ.val.map (lambdaTildeZero n) := by
  have h2n : 1 ≤ 2 * n := by omega
  have hdeg_le : (lambdaTildePoly n).natDegree ≤ n - 1 :=
    natDegree_lambdaTildePoly_le (by omega : 1 ≤ n)
  have hne : lambdaTildePoly n ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (1 / 9 : ℝ)) h0
    rw [Polynomial.eval_zero,
      lambdaTildePoly_eval_eq_zero_iff (by omega) (by norm_num) (by norm_num)] at hev
    have hmob : mobiusTransform (1 / 9 : ℝ) = -1 / 2 := by
      rw [mobiusTransform_def]
      have hsq : Real.sqrt (1 / 9 : ℝ) = 1 / 3 := by
        rw [show (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]
      norm_num
    rw [hmob] at hev
    have hmap : Polynomial.hirzebruchEulerianPoly ℝ (2 * n) =
        (Polynomial.hirzebruchEulerianPoly ℤ (2 * n)).map (Int.castRingHom ℝ) :=
      (Polynomial.map_hirzebruchEulerianPoly (Int.castRingHom ℝ) (2 * n)).symm
    rw [hmap] at hev
    have hdegZ : (Polynomial.hirzebruchEulerianPoly ℤ (2 * n)).natDegree ≤ 2 * n - 1 :=
      Polynomial.natDegree_hirzebruchEulerianPoly_le ℤ (2 * n)
    have h0Z : (Polynomial.hirzebruchEulerianPoly ℤ (2 * n)).coeff 0 = 1 := by
      rw [Polynomial.coeff_hirzebruchEulerianPoly_of_pos ℤ h2n 0,
        Nat.eulerianNumber_zero_right, Nat.cast_one]
    have hdZ : (Polynomial.hirzebruchEulerianPoly ℤ (2 * n)).coeff (2 * n - 1) = 1 := by
      rw [Polynomial.coeff_hirzebruchEulerianPoly_of_pos ℤ h2n (2 * n - 1),
        Nat.eulerianNumber_pred h2n, Nat.cast_one]
    exact int_poly_eval_neg_half_ne_zero (by omega) hdegZ h0Z hdZ hev
  have hdeg : (lambdaTildePoly n).natDegree = n - 1 := by
    refine le_antisymm hdeg_le ?_
    have hcard :
        (Finset.univ.val.map (lambdaTildeZero n)).card ≤ (lambdaTildePoly n).roots.card := by
      have hnodup : (Finset.univ.val.map (lambdaTildeZero n)).Nodup :=
        Finset.univ.nodup.map (strictMono_lambdaTildeZero n).injective
      refine Multiset.card_le_card ((Multiset.le_iff_subset hnodup).mpr ?_)
      intro x hx
      obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hx
      exact (Polynomial.mem_roots hne).mpr (lambdaTildeZero_spec hn k).2
    rw [Multiset.card_map, Finset.card_val, Finset.card_fin] at hcard
    exact le_trans hcard (Polynomial.card_roots' (lambdaTildePoly n))
  obtain ⟨hsplits, hroots⟩ :=
    splits_and_roots_of_strictMono hdeg (strictMono_lambdaTildeZero n)
      (fun k ↦ (lambdaTildeZero_spec hn k).2)
  exact ⟨hdeg, hsplits, hroots⟩

/-- The real root set of $\widetilde{\Xi}_n$ ($n \ge 2$) is precisely `{xiTildeZero n k | k}` and is
contained in $(0, 1)$. -/
theorem xiTildePoly_rootSet_eq {n : ℕ} (hn : 2 ≤ n) :
    (xiTildePoly n).rootSet ℝ = Set.range (xiTildeZero n) ∧
      (xiTildePoly n).rootSet ℝ ⊆ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨_, _, hroots⟩ := xiTildePoly_splits_and_roots hn
  have hset : (xiTildePoly n).rootSet ℝ = Set.range (xiTildeZero n) := by
    rw [Polynomial.rootSet_def, Polynomial.aroots_def, Algebra.algebraMap_self, Polynomial.map_id,
      hroots]
    ext x
    simp
  refine ⟨hset, ?_⟩
  rw [hset]
  rintro x ⟨k, rfl⟩
  exact (xiTildeZero_spec hn k).1

/-- The real root set of $\widetilde{\Lambda}_n$ ($n \ge 2$) is precisely
`{lambdaTildeZero n k | k}` and is contained in $(0, 1)$. -/
theorem lambdaTildePoly_rootSet_eq {n : ℕ} (hn : 2 ≤ n) :
    (lambdaTildePoly n).rootSet ℝ = Set.range (lambdaTildeZero n) ∧
      (lambdaTildePoly n).rootSet ℝ ⊆ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨_, _, hroots⟩ := lambdaTildePoly_splits_and_roots hn
  have hset : (lambdaTildePoly n).rootSet ℝ = Set.range (lambdaTildeZero n) := by
    rw [Polynomial.rootSet_def, Polynomial.aroots_def, Algebra.algebraMap_self, Polynomial.map_id,
      hroots]
    ext x
    simp
  refine ⟨hset, ?_⟩
  rw [hset]
  rintro x ⟨k, rfl⟩
  exact (lambdaTildeZero_spec hn k).1

end CanonicalZeros

end Papers.arxiv_2604_25970
