module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankur Singha, Jacob Finkenrath, Karl
   Jansen, Vipul Arora, Shinichi Nakajima, "Multilevel Plaquette-Space Sampling for Lattice
   Gauge Theories with Local Constraint Solves", arXiv:2609.35722 (v1),
   https://arxiv.org/abs/2609.35722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35722.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Degrees of Freedom and Nested Comb Spanning-Tree Gauge Fixing

This module formalizes the exact lattice degree-of-freedom identities, asymptotic determined
plaquette fractions, incremental multilevel free-plaquette counts, and the nested comb spanning
tree with existence and uniqueness of tree-gauge fixing for arbitrary gauge groups on periodic
$d$-dimensional hypercubic tori from `arXiv:2609.35722v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35722.plaquetteCount`, `Papers.arxiv_2609_35722.freePlaquetteCount`,
  `Papers.arxiv_2609_35722.determinedPlaquetteCount`,
  `Papers.arxiv_2609_35722.localBianchiCount`, `Papers.arxiv_2609_35722.determinedFraction`,
  `Papers.arxiv_2609_35722.tendsto_determinedFraction`: exact lattice degree-of-freedom counts,
  closed-form constraint counts, and large-volume limit $f_d \to 1 - 2 / d$.
- `Papers.arxiv_2609_35722.freePlaquetteCount_double_sub`: incremental free-plaquette count
  $(M^{(i)} - B^{(i)}) - (M^{(i-1)} - B^{(i-1)}) = (d - 1) V^{(i-1)}$ under single-direction
  lattice doubling.
- `Papers.arxiv_2609_35722.isCombTreeLink`, `Papers.arxiv_2609_35722.card_combTreeLinks`,
  `Papers.arxiv_2609_35722.combTreeGauge`, `Papers.arxiv_2609_35722.existsUnique_combTreeGauge`,
  `Papers.arxiv_2609_35722.combGauge_residual_root_conjugation`,
  `Papers.arxiv_2609_35722.holonomy_zero_of_combGauge`: nested comb spanning tree of cardinality
  $V - 1$, unique rooted tree-gauge fixing, residual root conjugation, and single-link Polyakov
  holonomy evaluation.

## Source correspondence

- `main/02_method.tex` (`sec:method`, plaquette and constraint counts $M, B$ and level increment
  $|F^{(i)}|$)
- `appendix/01_degrees_of_freedom.tex` (`app:dof`, `app:dof.tree`, `eq:dof_count`, `eq:frac_app`,
  `fig:dof`)
- `appendix/03_single_level.tex` (`eq:frac`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35722

open BigOperators Filter

/-! ### Exact Degree-of-Freedom Formulas and Asymptotic Determined Fraction -/

/-- Total number of elementary plaquettes $M = \binom{d}{2} V$ on a $d$-dimensional lattice with
`V` sites. -/
def plaquetteCount (d V : ℕ) : ℕ := Nat.choose d 2 * V

theorem plaquetteCount_def (d V : ℕ) : plaquetteCount d V = Nat.choose d 2 * V := by rfl

/-- Number of free plaquette variables $|F| = (d - 1)(V - 1)$ on a $d$-dimensional periodic lattice
with `V` sites. -/
def freePlaquetteCount (d V : ℕ) : ℕ := (d - 1) * (V - 1)

theorem freePlaquetteCount_def (d V : ℕ) : freePlaquetteCount d V = (d - 1) * (V - 1) := by rfl

/-- Number of determined plaquette variables $|D| = \binom{d}{2} V - (d - 1)(V - 1)$ fixed by
local Bianchi identities and global plane closures. -/
def determinedPlaquetteCount (d V : ℕ) : ℕ := Nat.choose d 2 * V - (d - 1) * (V - 1)

theorem determinedPlaquetteCount_def (d V : ℕ) :
    determinedPlaquetteCount d V = Nat.choose d 2 * V - (d - 1) * (V - 1) := by rfl

/-- Number of independent local cube Bianchi relations $(\binom{d}{2} - (d - 1))(V - 1)$. -/
def localBianchiCount (d V : ℕ) : ℕ := (Nat.choose d 2 - (d - 1)) * (V - 1)

theorem localBianchiCount_def (d V : ℕ) :
    localBianchiCount d V = (Nat.choose d 2 - (d - 1)) * (V - 1) := by rfl

/-- Fraction $f_d = |D| / (\binom{d}{2} V)$ of plaquettes determined by Bianchi and global closure
constraints. -/
noncomputable def determinedFraction (d V : ℕ) : ℝ :=
    (determinedPlaquetteCount d V : ℝ) / (plaquetteCount d V : ℝ)

theorem determinedFraction_def (d V : ℕ) :
    determinedFraction d V = (determinedPlaquetteCount d V : ℝ) / (plaquetteCount d V : ℝ) := by
  rfl

private lemma choose_two_add_eq (k : ℕ) :
    Nat.choose (2 + k) 2 = (k + 1) * k / 2 + (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hmul : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [show 2 + (k + 1) = (2 + k) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right, ih,
      hmul, Nat.add_mul_div_left _ _ zero_lt_two]
    omega

/-- Fixing $V - 1$ spanning-tree links out of $d V$ oriented links leaves $(d - 1) V + 1$
independent links. -/
theorem gaugeFixed_link_count {d V : ℕ} (hd : 1 ≤ d) (hV : 1 ≤ V) :
    d * V - (V - 1) = (d - 1) * V + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hV
  simp only [Nat.add_sub_cancel_left]
  have h : (1 + k) * (1 + m) = m + (k * (1 + m) + 1) := by ring
  omega

/-- Removing the $d$ global holonomies from the $(d - 1) V + 1$ tree-gauge-fixed links leaves
$(d - 1)(V - 1)$ free plaquette degrees of freedom. -/
theorem gaugeFixed_links_eq_holonomies_add_free {d V : ℕ} (hd : 1 ≤ d) (hV : 1 ≤ V) :
    (d - 1) * V + 1 = d + freePlaquetteCount d V := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hV
  simp only [freePlaquetteCount_def, Nat.add_sub_cancel_left]
  ring

/-- Total plaquette count splits into free and determined plaquette counts for $d \ge 2$ and
$V \ge 1$. -/
theorem plaquetteCount_eq_free_add_determined {d V : ℕ} (hd : 2 ≤ d) (hV : 1 ≤ V) :
    plaquetteCount d V = freePlaquetteCount d V + determinedPlaquetteCount d V := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hV
  simp only [plaquetteCount_def, freePlaquetteCount_def, determinedPlaquetteCount_def,
    choose_two_add_eq, show 2 + k - 1 = k + 1 by omega, show 1 + m - 1 = m by omega]
  have hle : (k + 1) * m ≤ ((k + 1) * k / 2 + (k + 1)) * (1 + m) :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
  omega

/-- Closed-form identity $B = \frac{(d-1)(d-2)}{2} V + (d - 1)$ for the number of independent
plaquette constraints when $d \ge 2$ and $V \ge 1$. -/
theorem determinedPlaquetteCount_eq_formula {d V : ℕ} (hd : 2 ≤ d) (hV : 1 ≤ V) :
    determinedPlaquetteCount d V = (d - 1) * (d - 2) / 2 * V + (d - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hV
  simp only [determinedPlaquetteCount_def, choose_two_add_eq,
    show 2 + k - 1 = k + 1 by omega, show 2 + k - 2 = k by omega, show 1 + m - 1 = m by omega]
  set q := (k + 1) * k / 2
  have hexp : (q + (k + 1)) * (1 + m) = (k + 1) * m + (q * (1 + m) + (k + 1)) := by ring
  omega

/-- Incremental free-plaquette count under single-direction doubling $V \mapsto 2 V$:
$(M_{\mathrm{f}} - B_{\mathrm{f}}) - (M_{\mathrm{c}} - B_{\mathrm{c}}) = (d - 1) V$. -/
theorem freePlaquetteCount_double_sub (d : ℕ) {V : ℕ} (hV : 1 ≤ V) :
    freePlaquetteCount d (2 * V) - freePlaquetteCount d V = (d - 1) * V := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hV
  simp only [freePlaquetteCount_def, show 2 * (1 + m) - 1 = 1 + 2 * m by omega,
    Nat.add_sub_cancel_left]
  have hexp : (d - 1) * (1 + 2 * m) = (d - 1) * m + (d - 1) * (1 + m) := by ring
  omega

/-- The determined plaquette count equals the sum of the $(\binom{d}{2} - (d - 1))(V - 1)$ local
Bianchi constraints and the $\binom{d}{2}$ global two-torus flux closures. -/
theorem localBianchiCount_add_choose_eq_determined {d V : ℕ} (hd : 2 ≤ d) (hV : 1 ≤ V) :
    localBianchiCount d V + Nat.choose d 2 = determinedPlaquetteCount d V := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hV
  simp only [localBianchiCount_def, determinedPlaquetteCount_def, choose_two_add_eq,
    show 2 + k - 1 = k + 1 by omega, show 1 + m - 1 = m by omega]
  set q := (k + 1) * k / 2
  rw [show q + (k + 1) - (k + 1) = q by omega]
  have h2 : (q + (k + 1)) * (1 + m) = (k + 1) * m + (q * m + (q + (k + 1))) := by ring
  omega

/-- Exact finite-volume formula $f_d = 1 - \frac{2}{d} + \frac{2}{d V}$ for the determined
plaquette fraction when $d \ge 2$ and $V \ge 1$. -/
theorem determinedFraction_eq {d V : ℕ} (hd : 2 ≤ d) (hV : 1 ≤ V) :
    determinedFraction d V = 1 - 2 / (d : ℝ) + 2 / ((d : ℝ) * (V : ℝ)) := by
  have hsplit := plaquetteCount_eq_free_add_determined hd hV
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hV_pos : (0 : ℝ) < (V : ℝ) := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith
  have hchoose_real : (Nat.choose d 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    have heven : Even ((k + 1) * k) := by
      rcases Nat.even_or_odd k with hk | hk
      · exact hk.mul_left (k + 1)
      · exact (hk.add_odd odd_one).mul_right k
    obtain ⟨r, hr⟩ := heven
    rw [choose_two_add_eq, show (k + 1) * k / 2 = r by omega]
    push_cast
    have hrR : ((k : ℝ) + 1) * (k : ℝ) = (r : ℝ) + (r : ℝ) := by exact_mod_cast hr
    linarith
  have hdet_real : (determinedPlaquetteCount d V : ℝ) =
      (plaquetteCount d V : ℝ) - (freePlaquetteCount d V : ℝ) := by
    have hcast : (plaquetteCount d V : ℝ) =
        (freePlaquetteCount d V : ℝ) + (determinedPlaquetteCount d V : ℝ) := by
      exact_mod_cast hsplit
    linarith
  rw [determinedFraction_def, hdet_real, plaquetteCount_def, freePlaquetteCount_def]
  push_cast [Nat.one_le_of_lt (lt_of_lt_of_le one_lt_two hd), hV]
  rw [hchoose_real]; field_simp; ring

/-- In two dimensions, the determined plaquette fraction is $f_2 = 1 / V$. -/
theorem determinedFraction_two {V : ℕ} (hV : 1 ≤ V) :
    determinedFraction 2 V = 1 / (V : ℝ) := by
  rw [determinedFraction_eq le_rfl hV]; push_cast; ring

/-- In four dimensions, the determined plaquette fraction is $f_4 = \frac{1}{2} + \frac{1}{2V}$. -/
theorem determinedFraction_four {V : ℕ} (hV : 1 ≤ V) :
    determinedFraction 4 V = 1 / 2 + 1 / (2 * (V : ℝ)) := by
  rw [determinedFraction_eq (by decide) hV]; push_cast; ring

/-- As the lattice volume $V \to \infty$, the determined plaquette fraction $f_d$ converges to
$1 - 2 / d$ for every $d \ge 2$. -/
theorem tendsto_determinedFraction (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun V : ℕ ↦ determinedFraction d V) atTop (nhds (1 - 2 / (d : ℝ))) := by
  have hlim : Tendsto (fun V : ℕ ↦ (1 - 2 / (d : ℝ)) + 2 / (d : ℝ) * ((V : ℝ))⁻¹) atTop
      (nhds ((1 - 2 / (d : ℝ)) + 2 / (d : ℝ) * 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with V hV
  rw [determinedFraction_eq hd hV]; ring

/-- Concrete degree-of-freedom counts for $(d = 2, V = 9)$, $(d = 4, V = 16)$, and
$(d = 4, V = 256)$. -/
theorem dof_concrete_benchmarks :
    (plaquetteCount 2 9 = 9 ∧ freePlaquetteCount 2 9 = 8 ∧ determinedPlaquetteCount 2 9 = 1) ∧
    (plaquetteCount 4 16 = 96 ∧ freePlaquetteCount 4 16 = 45 ∧
      determinedPlaquetteCount 4 16 = 51 ∧ localBianchiCount 4 16 = 45) ∧
    (plaquetteCount 4 256 = 1536 ∧ freePlaquetteCount 4 256 = 765 ∧
      determinedPlaquetteCount 4 256 = 771 ∧ localBianchiCount 4 256 = 765) := by
  decide

/-! ### Nested Comb Spanning Tree and Unique Tree-Gauge Fixing -/

private lemma zmod_natCast_sub_one_eq_neg_one (n : ℕ) [NeZero n] :
    ((n - 1 : ℕ) : ZMod n) = -1 := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h : ((n - 1 + 1 : ℕ) : ZMod n) = 0 := by
    rw [Nat.sub_add_cancel hn, ZMod.natCast_self]
  push_cast at h
  exact eq_neg_of_add_eq_zero_left h

private lemma zmod_val_add_one_of_lt {n : ℕ} [NeZero n] {t : ZMod n} (h : ZMod.val t + 1 < n) :
    ZMod.val (t + 1) = ZMod.val t + 1 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val t, ← Nat.cast_one, ← Nat.cast_add]
  exact ZMod.val_natCast_of_lt h

private lemma zmod_val_sub_one_of_ne_zero {n : ℕ} [NeZero n] {t : ZMod n} (ht : t ≠ 0) :
    ZMod.val (t - 1) + 1 = ZMod.val t := by
  have hpos : 1 ≤ ZMod.val t := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
    ht (by rw [← ZMod.natCast_zmod_val t, h0, Nat.cast_zero])
  have heq : t - 1 = ((ZMod.val t - 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_sub hpos, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [heq, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt t)),
    Nat.sub_add_cancel hpos]

/-- Predicate selecting the oriented links $(x, \mu)$ of the nested comb spanning tree on
`TorusSite d L`: $x_\mu$ does not wrap around and all higher coordinates $\nu > \mu$ vanish. -/
def isCombTreeLink {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) (μ : Fin d) : Prop :=
  ZMod.val (x μ) + 1 < L μ ∧ ∀ ν : Fin d, μ < ν → x ν = 0

theorem isCombTreeLink_def {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) (μ : Fin d) :
    isCombTreeLink x μ = (ZMod.val (x μ) + 1 < L μ ∧ ∀ ν : Fin d, μ < ν → x ν = 0) := by rfl

theorem isCombTreeLink_iff {d : ℕ} {L : Fin d → ℕ} {x : TorusSite d L} {μ : Fin d} :
    isCombTreeLink x μ ↔ ZMod.val (x μ) + 1 < L μ ∧ ∀ ν : Fin d, μ < ν → x ν = 0 := Iff.rfl

/-- Decidability of nested comb spanning-tree membership `isCombTreeLink x μ`. -/
instance instDecidableIsCombTreeLink {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) (μ : Fin d) :
    Decidable (isCombTreeLink x μ) :=
  inferInstanceAs (Decidable (ZMod.val (x μ) + 1 < L μ ∧ ∀ ν : Fin d, μ < ν → x ν = 0))

/-- Bijection from the nested comb spanning-tree links to the non-root torus sites $y \neq 0$,
sending each tree link $(x, \mu)$ to its target endpoint $x + \hat\mu$. -/
def combTreeLinkEquivNonzeroSite (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    { e : TorusSite d L × Fin d // isCombTreeLink e.1 e.2 } ≃ { y : TorusSite d L // y ≠ 0 } where
  toFun e :=
    ⟨shift e.1.1 e.1.2, fun h0 ↦ by
      have hval := zmod_val_add_one_of_lt e.2.1
      rw [← shift_apply_self e.1.1 e.1.2, h0] at hval; simp at hval⟩
  invFun y :=
    let S := Finset.univ.filter fun α : Fin d ↦ y.1 α ≠ 0
    have hS : S.Nonempty := by
      by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      refine y.2 (funext fun α ↦ by_contra fun hα ↦ ?_)
      have hmem : α ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩
      rw [hEmp] at hmem; exact Finset.notMem_empty α hmem
    let μ := S.max' hS
    ⟨(shiftInv y.1 μ, μ), by
      dsimp only
      have hyμ : y.1 μ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      refine ⟨?_, fun ν hμν ↦ ?_⟩
      · rw [shiftInv_def, Function.update_self, zmod_val_sub_one_of_ne_zero hyμ]
        exact ZMod.val_lt (y.1 μ)
      · have hyν : y.1 ν = 0 := by_contra fun hne ↦ not_le_of_gt hμν
          (Finset.le_max' S ν (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
        rw [shiftInv_def, Function.update_of_ne hμν.ne', hyν]⟩
  left_inv := by
    rintro ⟨⟨x, μ⟩, hx1, hx2⟩
    dsimp only at hx1 hx2
    have hyμ : shift x μ μ ≠ 0 := fun h0 ↦ by
      have hval := zmod_val_add_one_of_lt hx1
      rw [← shift_apply_self x μ, h0] at hval; simp at hval
    let S := Finset.univ.filter fun α : Fin d ↦ shift x μ α ≠ 0
    have hS : S.Nonempty := ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hyμ⟩⟩
    have hmax : S.max' hS = μ := le_antisymm
      (Finset.max'_le S hS μ fun α hα ↦ by
        by_contra hlt; push Not at hlt
        exact (Finset.mem_filter.mp hα).2 (by rw [shift_apply_of_ne x hlt.ne', hx2 α hlt]))
      (Finset.le_max' S μ (Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hyμ⟩))
    ext1; dsimp only; rw [Prod.mk.injEq]
    exact ⟨by rw [hmax, shiftInv_shift], hmax⟩
  right_inv := fun ⟨y, _⟩ ↦ by ext1; exact shift_shiftInv y _

/-- The nested comb spanning tree contains exactly $V - 1$ links. -/
theorem card_combTreeLinks (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card { e : TorusSite d L × Fin d // isCombTreeLink e.1 e.2 } =
      latticeVolume d L - 1 := by
  rw [Fintype.card_congr (combTreeLinkEquivNonzeroSite d L), Fintype.card_subtype_compl,
    card_torusSite, Fintype.card_unique]

/-- Partial site prefix keeping coordinates $\alpha < k$ of `x` and setting $\alpha \ge k$ to
`0`. -/
def combPrefix {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) (k : ℕ) : TorusSite d L :=
  fun α ↦ if α.val < k then x α else 0

theorem combPrefix_apply {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) (k : ℕ) (α : Fin d) :
    combPrefix x k α = if α.val < k then x α else 0 := by rfl

@[simp, grind =]
theorem combPrefix_zero {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) :
    combPrefix x 0 = 0 := by ext α; simp [combPrefix]

@[simp, grind =]
theorem combPrefix_all {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) :
    combPrefix x d = x := by ext α; simp [combPrefix, α.isLt]

/-- Shifting `combPrefix x k` along direction `k` by `ZMod.val (x k)` steps yields
`combPrefix x (k + 1)`. -/
theorem shiftNat_combPrefix_val {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    (x : TorusSite d L) {k : ℕ} (hk : k < d) :
    shiftNat (combPrefix x k) ⟨k, hk⟩ (ZMod.val (x ⟨k, hk⟩)) = combPrefix x (k + 1) := by
  ext α
  by_cases hα : α = ⟨k, hk⟩
  · subst hα; simp [shiftNat_def, combPrefix]
  · have hval : α.val ≠ k := fun hv ↦ hα (Fin.ext hv)
    rw [shiftNat_def, Function.update_of_ne hα]; simp only [combPrefix]
    split_ifs <;> first | rfl | omega

private lemma isCombTreeLink_shiftNat_combPrefix {d : ℕ} {L : Fin d → ℕ}
    (x : TorusSite d L) {k s : ℕ} (hk : k < d) (hs : s + 1 < L ⟨k, hk⟩) :
    isCombTreeLink (shiftNat (combPrefix x k) ⟨k, hk⟩ s) ⟨k, hk⟩ := by
  refine ⟨?_, fun ν hν ↦ ?_⟩
  · rw [shiftNat_def, Function.update_self]
    have hpre0 : combPrefix x k ⟨k, hk⟩ = 0 := by simp [combPrefix]
    rw [hpre0, zero_add, ZMod.val_natCast_of_lt (by omega)]
    exact hs
  · have hnlt : ¬ ν.val < k := not_lt_of_gt (Fin.lt_def.mp hν)
    rw [shiftNat_def, Function.update_of_ne hν.ne']
    simp [combPrefix, hnlt]

/-- Ordered product of links along the unique nested-comb path from `0` to `combPrefix x k`. -/
def combPathAux {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Monoid G]
    (U : LinkField d L G) (x : TorusSite d L) : ∀ k : ℕ, k ≤ d → G
  | 0, _ => 1
  | k + 1, hk =>
    combPathAux U x k (Nat.le_of_succ_le hk) *
      lineProduct U (combPrefix x k) ⟨k, hk⟩ (ZMod.val (x ⟨k, hk⟩))

/-- Explicit tree-gauge transformation fixing the root value `g 0 = g₀` and setting every nested
comb-tree link to `1`. -/
def combTreeGauge {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (g₀ : G) (x : TorusSite d L) : G :=
  g₀ * combPathAux U x d le_rfl

theorem combTreeGauge_def {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (g₀ : G) (x : TorusSite d L) :
    combTreeGauge U g₀ x = g₀ * combPathAux U x d le_rfl := by rfl

private lemma combPathAux_zero_site {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    {G : Type*} [Monoid G] (U : LinkField d L G) :
    ∀ k (hk : k ≤ d), combPathAux U 0 k hk = 1
  | 0, _ => rfl
  | k + 1, hk => by simp [combPathAux, combPathAux_zero_site U k (Nat.le_of_succ_le hk)]

@[simp, grind =]
theorem combTreeGauge_zero {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] {G : Type*} [Group G]
    (U : LinkField d L G) (g₀ : G) :
    combTreeGauge U g₀ 0 = g₀ := by
  simp [combTreeGauge_def, combPathAux_zero_site]

private lemma combPathAux_eq_of_trailing_zero {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    {G : Type*} [Monoid G] (U : LinkField d L G) {x : TorusSite d L} {m : ℕ} (hm : m ≤ d)
    (hz : ∀ ν : Fin d, m ≤ ν.val → x ν = 0) :
    ∀ k (hk : k ≤ d), m ≤ k → combPathAux U x k hk = combPathAux U x m hm
  | 0, _, hmk => by cases Nat.eq_zero_of_le_zero hmk; rfl
  | k + 1, hk, hmk => by
    by_cases heq : m = k + 1
    · subst heq; rfl
    · have hzk : x ⟨k, hk⟩ = 0 := hz ⟨k, hk⟩ (show m ≤ k by omega)
      simp [combPathAux, hzk,
        combPathAux_eq_of_trailing_zero U hm hz k (Nat.le_of_succ_le hk) (by omega)]

private lemma combPathAux_congr_prefix {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Monoid G]
    (U : LinkField d L G) {x y : TorusSite d L} :
    ∀ k (hk : k ≤ d), (∀ α : Fin d, α.val < k → x α = y α) →
      combPathAux U x k hk = combPathAux U y k hk
  | 0, _, _ => rfl
  | k + 1, hk, hxy => by
    have hpre : combPrefix x k = combPrefix y k := by
      ext α; simp only [combPrefix]; split_ifs with hα
      · exact hxy α (Nat.lt_succ_of_lt hα)
      · rfl
    simp only [combPathAux, hpre, hxy ⟨k, hk⟩ (Nat.lt_succ_self k),
      combPathAux_congr_prefix U k (Nat.le_of_succ_le hk) fun α hα ↦
        hxy α (Nat.lt_succ_of_lt hα)]

/-- `combTreeGauge U g₀` transforms every nested comb-tree link of `U` to the identity `1`. -/
theorem gaugeTransform_combTreeGauge_eq_one {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    {G : Type*} [Group G] (U : LinkField d L G) (g₀ : G) {x : TorusSite d L} {μ : Fin d}
    (hlink : isCombTreeLink x μ) :
    gaugeTransform (combTreeGauge U g₀) U x μ = 1 := by
  rcases hlink with ⟨hx1, hx2⟩
  have hz_x : ∀ ν : Fin d, μ.val + 1 ≤ ν.val → x ν = 0 := fun ν hν ↦ hx2 ν hν
  have hz_y : ∀ ν : Fin d, μ.val + 1 ≤ ν.val → shift x μ ν = 0 := fun ν hν ↦ by
    rw [shift_apply_of_ne x (fun h ↦ by subst h; omega), hx2 ν hν]
  have hpre_eq : combPrefix (shift x μ) μ.val = combPrefix x μ.val := by
    ext α; simp only [combPrefix]; split_ifs with hα
    · exact shift_apply_of_ne x (fun h ↦ by subst h; omega)
    · rfl
  have hpath_pre := combPathAux_congr_prefix U μ.val (Nat.le_of_lt μ.isLt)
    (y := x) (x := shift x μ) fun α hα ↦ shift_apply_of_ne x (fun h ↦ by subst h; omega)
  have hy_val : ZMod.val (shift x μ μ) = ZMod.val (x μ) + 1 := by
    rw [shift_apply_self]; exact zmod_val_add_one_of_lt hx1
  have hpre_succ : combPrefix x (μ.val + 1) = x := by
    ext α; simp only [combPrefix]; split_ifs with hα
    · rfl
    · exact (hz_x α (by omega)).symm
  have hstep : combPathAux U (shift x μ) d le_rfl = combPathAux U x d le_rfl * U x μ := by
    rw [combPathAux_eq_of_trailing_zero U μ.isLt hz_y d le_rfl μ.isLt,
      combPathAux_eq_of_trailing_zero U μ.isLt hz_x d le_rfl μ.isLt]
    simp only [combPathAux, Fin.eta, hpath_pre, hpre_eq, hy_val, lineProduct_succ,
      shiftNat_combPrefix_val x μ.isLt, hpre_succ, mul_assoc]
  rw [gaugeTransform_apply, combTreeGauge_def, combTreeGauge_def, hstep]; group

private lemma eq_mul_combPathAux_of_combGauge {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    {G : Type*} [Group G] {U : LinkField d L G} {g : TorusSite d L → G}
    (hg : ∀ x μ, isCombTreeLink x μ → gaugeTransform g U x μ = 1) (x : TorusSite d L) :
    g x = g 0 * combPathAux U x d le_rfl := by
  suffices h : ∀ k (hk : k ≤ d), g (combPrefix x k) = g 0 * combPathAux U x k hk by
    simpa [combPrefix_all] using h d le_rfl
  intro k hk; induction k with
  | zero => simp [combPathAux]
  | succ k ih =>
    let μ : Fin d := ⟨k, hk⟩
    have hseg : ∀ s, s ≤ ZMod.val (x μ) →
        g (shiftNat (combPrefix x k) μ s) =
          g (combPrefix x k) * lineProduct U (combPrefix x k) μ s := fun s hs ↦ by
      induction s with
      | zero => simp
      | succ s ihs =>
        have h1 := hg _ μ (isCombTreeLink_shiftNat_combPrefix x hk
          (lt_of_le_of_lt hs (ZMod.val_lt (x μ))))
        rw [gaugeTransform_apply, mul_inv_eq_one] at h1
        rw [shiftNat_succ, ← h1, ihs (Nat.le_of_succ_le hs), lineProduct_succ, mul_assoc]
    have hk_eq := hseg (ZMod.val (x μ)) le_rfl
    rw [shiftNat_combPrefix_val x hk] at hk_eq
    rw [hk_eq, ih (Nat.le_of_succ_le hk)]; simp [combPathAux, μ, mul_assoc]

/-- Existence and uniqueness of tree-gauge fixing on the nested comb spanning tree: for any gauge
group `G`, link field `U`, and root gauge element `g₀`, there is a unique gauge transformation `g`
with `g 0 = g₀` sending every comb-tree link to `1`. -/
theorem existsUnique_combTreeGauge {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    {G : Type*} [Group G] (U : LinkField d L G) (g₀ : G) :
    ∃! g : TorusSite d L → G,
      g 0 = g₀ ∧ ∀ x μ, isCombTreeLink x μ → gaugeTransform g U x μ = 1 := by
  refine ⟨combTreeGauge U g₀, ⟨combTreeGauge_zero U g₀, fun x μ h ↦
    gaugeTransform_combTreeGauge_eq_one U g₀ h⟩, ?_⟩
  rintro g ⟨rfl, hg⟩; ext x; exact eq_mul_combPathAux_of_combGauge hg x

/-- Residual root-conjugation covariance of comb gauge: if `g₁` and `g₂` both gauge `U` into comb
gauge, then `g₂ x = c * g₁ x` for the constant `c = g₂ 0 * (g₁ 0)⁻¹`, conjugating every link and
root Polyakov holonomy uniformly by `c`. -/
theorem combGauge_residual_root_conjugation {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    {G : Type*} [Group G] {U : LinkField d L G} {g₁ g₂ : TorusSite d L → G}
    (hg₁ : ∀ x μ, isCombTreeLink x μ → gaugeTransform g₁ U x μ = 1)
    (hg₂ : ∀ x μ, isCombTreeLink x μ → gaugeTransform g₂ U x μ = 1) :
    let c := g₂ 0 * (g₁ 0)⁻¹
    (∀ x, g₂ x = c * g₁ x) ∧
    (∀ x μ, gaugeTransform g₂ U x μ = c * gaugeTransform g₁ U x μ * c⁻¹) ∧
    (∀ μ, holonomy (gaugeTransform g₂ U) 0 μ = c * holonomy (gaugeTransform g₁ U) 0 μ * c⁻¹) := by
  intro c
  have hrel : ∀ x, g₂ x = c * g₁ x := fun x ↦ by
    rw [eq_mul_combPathAux_of_combGauge hg₂ x, eq_mul_combPathAux_of_combGauge hg₁ x]
    simp [c, mul_assoc]
  have hgt : gaugeTransform g₂ U = gaugeTransform (fun _ ↦ c) (gaugeTransform g₁ U) := by
    rw [← gaugeTransform_mul]; congr 1; ext x; exact hrel x
  refine ⟨hrel, fun x μ ↦ ?_, fun μ ↦ ?_⟩
  · rw [hgt, gaugeTransform_apply]
  · rw [hgt, holonomy_gaugeTransform]

/-- In comb gauge, every link along the cycle through `0` in direction `μ` except the final
wrap-around link at `shiftInv 0 μ` belongs to the tree, so `holonomy U 0 μ = U (shiftInv 0 μ) μ`. -/
theorem holonomy_zero_of_combGauge {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    {G : Type*} [Group G] {U : LinkField d L G}
    (hU : ∀ x μ, isCombTreeLink x μ → U x μ = 1) (μ : Fin d) :
    holonomy U 0 μ = U (shiftInv 0 μ) μ := by
  have hpos : 1 ≤ L μ := Nat.pos_of_ne_zero (NeZero.ne (L μ))
  have hline_one : ∀ s, s + 1 ≤ L μ → lineProduct U 0 μ s = 1 := fun s hs ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      have htree : isCombTreeLink (shiftNat (0 : TorusSite d L) μ s) μ :=
        ⟨by rw [shiftNat_def, Function.update_self, Pi.zero_apply, zero_add,
              ZMod.val_natCast_of_lt (by omega)]; omega,
         fun ν hμν ↦ by rw [shiftNat_def, Function.update_of_ne hμν.ne', Pi.zero_apply]⟩
      rw [lineProduct_succ, ih (by omega), hU _ μ htree, one_mul]
  rw [holonomy_def, show L μ = (L μ - 1) + 1 by omega, lineProduct_succ,
    hline_one (L μ - 1) (by omega), one_mul]
  congr 1; ext ν
  by_cases hν : ν = μ
  · subst hν; simp [shiftNat_def, shiftInv_def, zmod_natCast_sub_one_eq_neg_one]
  · simp [shiftNat_def, shiftInv_def, hν]

end Papers.arxiv_2609_35722
