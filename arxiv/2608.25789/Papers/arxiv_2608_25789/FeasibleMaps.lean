module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cotrina, Raúl Fierro, Rubén López,
   "Sequential Stability of the Value Function and the Solution Mapping in Berge's Maximum
   Theorem via Variational Convergence", arXiv:2608.25789, https://arxiv.org/abs/2608.25789.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_25789/README.md.
-/

public import Papers.arxiv_2608_25789.FunctionLimits
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Berge's Maximum Theorem, Feasible Mappings, and Boundedness Properties

Classical continuity properties of the value function and solution mapping in Berge's maximum
theorem, convergence and continuity properties of interval, unexplicit, and inequality mappings,
composition and finite Cartesian products of multifunctions, and boundedness/empty-fiber
consequences for approximate feasible and solution mappings.

## Main declarations

- `Papers.arxiv_2608_25789.exists_mem_solMap_of_isCompact_of_usc`,
  `Papers.arxiv_2608_25789.lowerSemicontinuous_valueFn`,
  `Papers.arxiv_2608_25789.prop_berge_a`, `Papers.arxiv_2608_25789.prop_berge_b`,
  `Papers.arxiv_2608_25789.prop_berge_c`: Weierstrass attainment and classical Berge maximum
  theorem for semicontinuous and continuous parametric optimization problems.
- `Papers.arxiv_2608_25789.intervalMap`, `Papers.arxiv_2608_25789.openIntervalMap`,
  `Papers.arxiv_2608_25789.constMap`, `Papers.arxiv_2608_25789.ineqMap`,
  `Papers.arxiv_2608_25789.strictIneqMap`,
  `Papers.arxiv_2608_25789.prop_ex_feas_mappings_interval`,
  `Papers.arxiv_2608_25789.prop_ex_feas_mappings_const`,
  `Papers.arxiv_2608_25789.prop_ex_feas_mappings_ineq`,
  `Papers.arxiv_2608_25789.remark_stationary_osc`: convergence and outer semicontinuity criteria
  for interval, unexplicit, and inequality mappings.
- `Papers.arxiv_2608_25789.compMap`, `Papers.arxiv_2608_25789.prodMap`,
  `Papers.arxiv_2608_25789.prop_l1_a`, `Papers.arxiv_2608_25789.prop_l1_b_repaired_g`,
  `Papers.arxiv_2608_25789.prop_l1_b_repaired_c`,
  `Papers.arxiv_2608_25789.prop_l1_c_repaired_g`,
  `Papers.arxiv_2608_25789.prop_l1_c_repaired_c`,
  `Papers.arxiv_2608_25789.prop_l1_bc_counterexample`,
  `Papers.arxiv_2608_25789.prop_l2_a`, `Papers.arxiv_2608_25789.prop_l2_b`,
  `Papers.arxiv_2608_25789.prop_l2_c_repaired_g`,
  `Papers.arxiv_2608_25789.prop_l2_c_repaired_c`,
  `Papers.arxiv_2608_25789.prop_l2_c_counterexample`: graphical and continuous convergence of
  compositions and finite Cartesian products, together with counterexamples and repaired forms.
- `Papers.arxiv_2608_25789.prop_elb_cont`, `Papers.arxiv_2608_25789.prop_elb_cont1`:
  properties of `elb`, `eub`, and `selb` and their inheritance by approximate solution mappings.

## Source correspondence

- `ArXiv.tex`, Section 2:
  - Proposition 2.2 (`\label{prop:berge-prop}`, lines 235–243): `prop_berge_a`, `prop_berge_b`,
    `prop_berge_c` (with `lowerSemicontinuous_valueFn` and
    `exists_mem_solMap_of_isCompact_of_usc`).
  - Proposition 2.4 (`\label{prop:ex-feas-mappings}`, lines 454–493) and Remark 2.6 (lines
    495–498): `intervalMap`, `openIntervalMap`, `constMap`, `ineqMap`, `strictIneqMap`,
    `prop_ex_feas_mappings_interval`, `prop_ex_feas_mappings_const`, `prop_ex_feas_mappings_ineq`,
    `remark_stationary_osc`.
  - Proposition 2.5 (`\label{l1}`, lines 502–525) and Remark (lines 526–528): `compMap`,
    `prop_l1_a`, `prop_l1_b_repaired_g`, `prop_l1_b_repaired_c`, `prop_l1_c_repaired_g`,
    `prop_l1_c_repaired_c`, `prop_l1_bc_counterexample`, `remark_image_tendstoPK`.
  - Proposition 2.6 (`\label{l2}`, lines 530–547) and Remark (lines 549–551): `prodMap`,
    `prop_l2_a`, `prop_l2_b`, `prop_l2_c_repaired_g`, `prop_l2_c_repaired_c`,
    `prop_l2_c_counterexample`, `remark_prod_tendstoPK`.
  - Proposition 2.7 (`\label{prop:elb-cont}`, lines 575–599): `prop_elb_cont`.
  - Proposition 2.8 (`\label{prop:elb-cont1}`, lines 603–613): `prop_elb_cont1`.

## Formalization Notes

- In `ArXiv.tex` (`arXiv:2608.25789`), Proposition 2.5(b) asserts that
  $\Psi_1 \subseteq g\text{-}\liminf_k \Psi_1^k$ and $\Psi_2 \subseteq c\text{-}\liminf_k \Psi_2^k$
  imply $(\Psi_2 \circ \Psi_1) \subseteq c\text{-}\liminf_k (\Psi_2^k \circ \Psi_1^k)$, and
  Proposition 2.5(c) deduces $\Psi_2^k \circ \Psi_1^k \xrightarrow{c} \Psi_2 \circ \Psi_1$ when
  $\Psi_1^k \xrightarrow{g} \Psi_1$ is `elb` and $\Psi_2^k \xrightarrow{c} \Psi_2$. Because
  graphical inner convergence produces a parameter sequence $(x^k, y^k) \to (x, y)$ rather than
  lifting an arbitrary sequence $x^k \to x$, both continuous-limit conclusions need not hold when
  $\Psi_1^k \xrightarrow{g} \Psi_1$ is not continuously convergent (`prop_l1_bc_counterexample`).
  Under the stated hypotheses one obtains the graphical inner/full limits (`prop_l1_b_repaired_g`,
  `prop_l1_c_repaired_g`), while strengthening the assumption on $\{\Psi_1^k\}$ to continuous
  inner/full convergence yields the continuous limits (`prop_l1_b_repaired_c`,
  `prop_l1_c_repaired_c`).
- For the same reason, the first assertion of Proposition 2.6(c), stating that
  $\Phi_1^k \xrightarrow{g} \Phi_1$ and $\Phi_m^k \xrightarrow{c} \Phi_m$ ($m \ge 2$) imply
  $\prod_m \Phi_m^k \xrightarrow{c} \prod_m \Phi_m$, need not hold (`prop_l2_c_counterexample`);
  those hypotheses yield graphical convergence (`prop_l2_c_repaired_g`), whereas continuous
  convergence of all factors yields continuous convergence of the product (`prop_l2_c_repaired_c`,
  matching the second sentence of Proposition 2.6(c)). See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set TopologicalSpace Topology

namespace Papers.arxiv_2608_25789

/-! ### Classical Berge Maximum Theorem -/

/-- Weierstrass maximum theorem for upper semicontinuous `EReal`-valued functions on a nonempty
compact set. -/
theorem exists_mem_solMap_of_isCompact_of_usc {X Y : Type*} [TopologicalSpace X]
    {u : X → Y → EReal} {Φ : Y → Set X} {y : Y}
    (hc : IsCompact (Φ y)) (hne : (Φ y).Nonempty)
    (husc : UpperSemicontinuous (fun x ↦ u x y)) :
    (solMap u Φ y).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := husc.upperSemicontinuousOn (Φ y) |>.exists_isMaxOn hne hc
  refine ⟨x, hx, le_antisymm (le_valueFn hx) ?_⟩
  exact iSup₂_le fun z hz ↦ hmax hz

/-- Lower semicontinuity of the parametric value function under lower semicontinuity of the
objective function and lower hemicontinuity of the feasible mapping. -/
theorem lowerSemicontinuous_valueFn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {u : X → Y → EReal} {Φ : Y → Set X}
    (hu : LowerSemicontinuous (fun p : X × Y ↦ u p.1 p.2))
    (hlhc : LowerHemicontinuous Φ) :
    LowerSemicontinuous (valueFn u Φ) := by
  intro y r hr
  change r < valueFn u Φ y at hr
  rw [valueFn_def, lt_iSup_iff] at hr
  obtain ⟨x₀, hr⟩ := hr
  rw [lt_iSup_iff] at hr
  obtain ⟨hx₀Φ, hrx₀⟩ := hr
  have hopen : IsOpen {p : X × Y | r < u p.1 p.2} :=
    isOpen_iff_mem_nhds.mpr fun p hp ↦ hu p r hp
  obtain ⟨UX, UY, hUX, hUY, hx₀UX, hyUY, hprod⟩ :=
    isOpen_prod_iff.mp hopen x₀ y hrx₀
  have hevX : ∀ᶠ z in 𝓝 y, (Φ z ∩ UX).Nonempty :=
    lowerHemicontinuousAt_iff.mp (hlhc y) UX hUX ⟨x₀, hx₀Φ, hx₀UX⟩
  filter_upwards [hevX, hUY.mem_nhds hyUY] with z ⟨xz, hxzΦ, hxzUX⟩ hzUY
  have hlt : r < u xz z := @hprod (xz, z) ⟨hxzUX, hzUY⟩
  exact hlt.trans_le (le_valueFn hxzΦ)

/-- Lower semicontinuity of the parametric value function when the objective function is lower
semicontinuous and the feasible mapping is nonempty-valued and lower hemicontinuous. -/
theorem prop_berge_a {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {u : X → Y → EReal} {Φ : Y → Set X} :
    LowerSemicontinuous (fun p : X × Y ↦ u p.1 p.2) →
      IsNonemptyValued Φ →
      LowerHemicontinuous Φ →
      LowerSemicontinuous (valueFn u Φ) :=
  fun hu _ hlhc ↦ lowerSemicontinuous_valueFn hu hlhc

/-- Upper semicontinuity of the parametric value function when the objective function is upper
semicontinuous and the feasible mapping is nonempty-valued, compact-valued, and upper
hemicontinuous. -/
theorem prop_berge_b {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {u : X → Y → EReal} {Φ : Y → Set X} :
    UpperSemicontinuous (fun p : X × Y ↦ u p.1 p.2) →
      IsNonemptyValued Φ →
      IsCompactValued Φ →
      UpperHemicontinuous Φ →
      UpperSemicontinuous (valueFn u Φ) := by
  intro hu hne hcomp huhc y r hr
  have hopen : IsOpen {p : X × Y | u p.1 p.2 < r} :=
    isOpen_iff_mem_nhds.mpr fun p hp ↦ hu p r hp
  have hsub : Φ y ×ˢ ({y} : Set Y) ⊆ {p : X × Y | u p.1 p.2 < r} := by
    rintro ⟨x, z⟩ ⟨hxΦ, hzy⟩
    dsimp at hxΦ hzy
    rw [mem_singleton_iff] at hzy
    rw [hzy]
    exact (le_valueFn hxΦ).trans_lt hr
  obtain ⟨UX, UY, hUX, hUY, hΦUX, hyUY, hprod⟩ :=
    generalized_tube_lemma (hcomp y) isCompact_singleton hopen hsub
  have hevX : ∀ᶠ z in 𝓝 y, Φ z ⊆ UX :=
    upperHemicontinuous_iff_forall_isOpen.mp huhc y UX hUX hΦUX
  have hy_mem : y ∈ UY := singleton_subset_iff.mp hyUY
  filter_upwards [hevX, hUY.mem_nhds hy_mem] with z hΦz hzUY
  have husc_z : UpperSemicontinuous (fun x ↦ u x z) :=
    hu.comp (Continuous.prodMk_left z)
  obtain ⟨xz, hxzΦ, hval⟩ := exists_mem_solMap_of_isCompact_of_usc (hcomp z) (hne z) husc_z
  change valueFn u Φ z < r
  rw [← hval]
  exact @hprod (xz, z) ⟨hΦz hxzΦ, hzUY⟩

/-- Berge's maximum theorem for continuous real-valued objective functions and nonempty-valued,
compact-valued, $K$-continuous feasible mappings: the value function is continuous and the
solution mapping is nonempty-valued, compact-valued, and upper hemicontinuous. -/
theorem prop_berge_c {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {u : X → Y → ℝ} {Φ : Y → Set X} :
    Continuous (fun p : X × Y ↦ u p.1 p.2) →
      IsNonemptyValued Φ →
      IsCompactValued Φ →
      IsKContinuousMap Φ →
      Continuous (valueFn (fun x y ↦ (u x y : EReal)) Φ) ∧
        IsNonemptyValued (solMap (fun x y ↦ (u x y : EReal)) Φ) ∧
        IsCompactValued (solMap (fun x y ↦ (u x y : EReal)) Φ) ∧
        UpperHemicontinuous (solMap (fun x y ↦ (u x y : EReal)) Φ) := by
  intro hu hne hcomp ⟨huhc, hlhc⟩
  let u' : X → Y → EReal := fun x y ↦ (u x y : EReal)
  have hu' : Continuous (fun p : X × Y ↦ u' p.1 p.2) :=
    continuous_coe_real_ereal.comp hu
  have hv_lsc : LowerSemicontinuous (valueFn u' Φ) :=
    prop_berge_a hu'.lowerSemicontinuous hne hlhc
  have hv_usc : UpperSemicontinuous (valueFn u' Φ) :=
    prop_berge_b hu'.upperSemicontinuous hne hcomp huhc
  have hv_cont : Continuous (valueFn u' Φ) :=
    continuous_iff_lower_upperSemicontinuous.mpr ⟨hv_lsc, hv_usc⟩
  have hS_ne : IsNonemptyValued (solMap u' Φ) := fun y ↦
    exists_mem_solMap_of_isCompact_of_usc (hcomp y) (hne y)
      (hu'.upperSemicontinuous.comp (Continuous.prodMk_left y))
  have hS_comp : IsCompactValued (solMap u' Φ) := fun y ↦ by
    have heq : solMap u' Φ y = Φ y ∩ {x | valueFn u' Φ y ≤ u' x y} := by
      ext x
      simp only [mem_solMap_iff, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨hxΦ, hval⟩ ↦ ⟨hxΦ, hval.ge⟩,
        fun ⟨hxΦ, hle⟩ ↦ ⟨hxΦ, le_antisymm (le_valueFn hxΦ) hle⟩⟩
    rw [heq]
    have hu_y_usc : UpperSemicontinuous (fun x ↦ u' x y) :=
      hu'.upperSemicontinuous.comp (Continuous.prodMk_left y)
    exact (hcomp y).inter_right (hu_y_usc.isClosed_preimage (valueFn u' Φ y))
  have hS_uhc : UpperHemicontinuous (solMap u' Φ) := by
    rw [upperHemicontinuous_iff_forall_isOpen]
    intro y₀ V hV hSV
    let K : Set X := Φ y₀ ∩ Vᶜ
    have hK_comp : IsCompact K := (hcomp y₀).inter_right hV.isClosed_compl
    let W : Set (X × Y) := {p | u' p.1 p.2 < valueFn u' Φ p.2}
    have hW_open : IsOpen W := isOpen_lt hu' (hv_cont.comp continuous_snd)
    have hKW : K ×ˢ ({y₀} : Set Y) ⊆ W := by
      rintro ⟨x, y⟩ ⟨⟨hxΦ, hxV⟩, hy⟩
      dsimp at hxΦ hxV hy
      rw [mem_singleton_iff] at hy
      rw [hy]
      change u' x y₀ < valueFn u' Φ y₀
      have hne_val : u' x y₀ ≠ valueFn u' Φ y₀ := fun heq ↦ hxV (hSV ⟨hxΦ, heq⟩)
      exact lt_of_le_of_ne (le_valueFn hxΦ) hne_val
    obtain ⟨UX, UY, hUX, hUY, hKUX, hy₀UY, hprod⟩ :=
      generalized_tube_lemma hK_comp isCompact_singleton hW_open hKW
    have hΦ_sub : Φ y₀ ⊆ V ∪ UX := fun x hxΦ ↦ by
      by_cases hxV : x ∈ V
      · exact Or.inl hxV
      · exact Or.inr (hKUX ⟨hxΦ, hxV⟩)
    have hevΦ : ∀ᶠ y in 𝓝 y₀, Φ y ⊆ V ∪ UX :=
      upperHemicontinuous_iff_forall_isOpen.mp huhc y₀ (V ∪ UX) (hV.union hUX) hΦ_sub
    have hy₀_mem : y₀ ∈ UY := singleton_subset_iff.mp hy₀UY
    filter_upwards [hevΦ, hUY.mem_nhds hy₀_mem] with y hΦy hyUY x ⟨hxΦ, hval⟩
    rcases hΦy hxΦ with hxV | hxUX
    · exact hxV
    · have hlt : u' x y < valueFn u' Φ y := @hprod (x, y) ⟨hxUX, hyUY⟩
      exact (hlt.ne hval).elim
  exact ⟨hv_cont, hS_ne, hS_comp, hS_uhc⟩

/-! ### Feasible Mapping Classes -/

/-- Closed interval multifunction $\Psi_1(y) = \{x \in \mathbb{R} \mid f(y) \le x \le g(y)\}$
for extended-real functions $f, g : Y \to \overline{\mathbb{R}}$. -/
def intervalMap {Y : Type*} (f g : Y → EReal) (y : Y) : Set ℝ :=
  {x : ℝ | f y ≤ (x : EReal) ∧ (x : EReal) ≤ g y}

lemma intervalMap_def {Y : Type*} (f g : Y → EReal) (y : Y) :
    intervalMap f g y = {x : ℝ | f y ≤ (x : EReal) ∧ (x : EReal) ≤ g y} := rfl

@[simp, grind =]
lemma mem_intervalMap_iff {Y : Type*} {f g : Y → EReal} {y : Y} {x : ℝ} :
    x ∈ intervalMap f g y ↔ f y ≤ (x : EReal) ∧ (x : EReal) ≤ g y := Iff.rfl

/-- Open interval multifunction
$\overset{\circ}{\Psi}_1(y) = \{x \in \mathbb{R} \mid f(y) < x < g(y)\}$ for extended-real
functions $f, g : Y \to \overline{\mathbb{R}}$. -/
def openIntervalMap {Y : Type*} (f g : Y → EReal) (y : Y) : Set ℝ :=
  {x : ℝ | f y < (x : EReal) ∧ (x : EReal) < g y}

lemma openIntervalMap_def {Y : Type*} (f g : Y → EReal) (y : Y) :
    openIntervalMap f g y = {x : ℝ | f y < (x : EReal) ∧ (x : EReal) < g y} := rfl

@[simp, grind =]
lemma mem_openIntervalMap_iff {Y : Type*} {f g : Y → EReal} {y : Y} {x : ℝ} :
    x ∈ openIntervalMap f g y ↔ f y < (x : EReal) ∧ (x : EReal) < g y := Iff.rfl

/-- Constant (unexplicit) multifunction $\Psi_2(y) \equiv C$. -/
def constMap (Y : Type*) {X : Type*} (C : Set X) : Y → Set X := fun _ ↦ C

lemma constMap_def (Y : Type*) {X : Type*} (C : Set X) (y : Y) : constMap Y C y = C := rfl

@[simp, grind =]
lemma mem_constMap_iff {Y X : Type*} {C : Set X} {y : Y} {x : X} :
    x ∈ constMap Y C y ↔ x ∈ C := Iff.rfl

/-- Inequality multifunction
$\Psi_3(y) = \{x \in X \mid \forall i \in \mathrm{Fin}\,p,\; g_i(x, y) \le 0\}$. -/
def ineqMap {Y X : Type*} {p : ℕ} (g : Fin p → X → Y → EReal) (y : Y) : Set X :=
  {x | ∀ i : Fin p, g i x y ≤ 0}

lemma ineqMap_def {Y X : Type*} {p : ℕ} (g : Fin p → X → Y → EReal) (y : Y) :
    ineqMap g y = {x | ∀ i : Fin p, g i x y ≤ 0} := rfl

@[simp, grind =]
lemma mem_ineqMap_iff {Y X : Type*} {p : ℕ} {g : Fin p → X → Y → EReal} {y : Y} {x : X} :
    x ∈ ineqMap g y ↔ ∀ i : Fin p, g i x y ≤ 0 := Iff.rfl

/-- Strict inequality multifunction
$\overset{\circ}{\Psi}_3(y) = \{x \in X \mid \forall i \in \mathrm{Fin}\,p,\; g_i(x, y) < 0\}$. -/
def strictIneqMap {Y X : Type*} {p : ℕ} (g : Fin p → X → Y → EReal) (y : Y) : Set X :=
  {x | ∀ i : Fin p, g i x y < 0}

lemma strictIneqMap_def {Y X : Type*} {p : ℕ} (g : Fin p → X → Y → EReal) (y : Y) :
    strictIneqMap g y = {x | ∀ i : Fin p, g i x y < 0} := rfl

@[simp, grind =]
lemma mem_strictIneqMap_iff {Y X : Type*} {p : ℕ} {g : Fin p → X → Y → EReal} {y : Y} {x : X} :
    x ∈ strictIneqMap g y ↔ ∀ i : Fin p, g i x y < 0 := Iff.rfl

/-- Outer graphical and inner continuous convergence properties for closed and open interval
mappings defined by extended-real endpoint functions. -/
theorem prop_ex_feas_mappings_interval {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    {fk gk : ℕ → Y → EReal} {f g : Y → EReal} :
    (f ≤ eLiminf fk → hLimsup gk ≤ g →
      ∀ y : Y, gLimsup (fun k ↦ intervalMap (fk k) (gk k)) y ⊆ intervalMap f g y) ∧
    (hLimsup fk ≤ f → g ≤ eLiminf gk →
      ∀ y : Y, openIntervalMap f g y ⊆ cLiminf (fun k ↦ openIntervalMap (fk k) (gk k)) y) := by
  refine ⟨fun hf hg y x hx ↦ ?_, fun hf hg y x hx yk hyk ↦ ?_⟩
  · obtain ⟨φ, yk, xk, hφ, hyk, hxk, hmem⟩ := mem_gLimsup_iff_exists_subseq.mp hx
    have hfx : f y ≤ liminf (fun j ↦ fk (φ j) (yk j)) atTop :=
      le_eLiminf_iff_subseq.mp hf y φ yk hφ hyk
    have hgx : limsup (fun j ↦ gk (φ j) (yk j)) atTop ≤ g y :=
      hLimsup_le_iff_subseq.mp (hg y) φ yk hφ hyk
    have hfk_le : liminf (fun j ↦ fk (φ j) (yk j)) atTop ≤ (x : EReal) := by
      have hlim : liminf (fun j ↦ (xk j : EReal)) atTop = (x : EReal) :=
        (EReal.tendsto_coe.mpr hxk).liminf_eq
      rw [← hlim]
      exact liminf_le_liminf (Eventually.of_forall fun j ↦ (hmem j).1)
        (by isBoundedDefault) (by isBoundedDefault)
    have hle_gk : (x : EReal) ≤ limsup (fun j ↦ gk (φ j) (yk j)) atTop := by
      have hlim : limsup (fun j ↦ (xk j : EReal)) atTop = (x : EReal) :=
        (EReal.tendsto_coe.mpr hxk).limsup_eq
      rw [← hlim]
      exact limsup_le_limsup (Eventually.of_forall fun j ↦ (hmem j).2)
        (by isBoundedDefault) (by isBoundedDefault)
    exact ⟨hfx.trans hfk_le, hle_gk.trans hgx⟩
  · rcases hx with ⟨hfx, hgx⟩
    have hsup : limsup (fun k ↦ fk k (yk k)) atTop < (x : EReal) :=
      (hLimsup_le_iff.mp hf y yk hyk).trans_lt hfx
    have hinf : (x : EReal) < liminf (fun k ↦ gk k (yk k)) atTop :=
      hgx.trans_le (le_eLiminf_iff.mp hg y yk hyk)
    have hev1 : ∀ᶠ k in atTop, fk k (yk k) < (x : EReal) :=
      eventually_lt_of_limsup_lt hsup (by isBoundedDefault)
    have hev2 : ∀ᶠ k in atTop, (x : EReal) < gk k (yk k) :=
      eventually_lt_of_lt_liminf hinf (by isBoundedDefault)
    exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
      ⟨fun _ ↦ x, tendsto_const_nhds, hev1.and hev2⟩

/-- Equivalence between Painlevé–Kuratowski set-limit inclusions and multifunction limit inclusions
for constant (unexplicit) mappings. -/
theorem prop_ex_feas_mappings_const {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [Nonempty Y] {Ck : ℕ → Set X} {C : Set X} :
    ((C ⊆ TopologicalSpace.seqSetLiminf Ck ↔
        ∀ y : Y, constMap Y C y ⊆ cLiminf (fun k ↦ constMap Y (Ck k)) y) ∧
     (TopologicalSpace.seqSetLimsup Ck ⊆ C ↔
        ∀ y : Y, gLimsup (fun k ↦ constMap Y (Ck k)) y ⊆ constMap Y C y)) := by
  refine ⟨⟨fun h y x hx yk _ ↦ h hx, fun h x hx ↦ ?_⟩,
      ⟨fun h y x hx ↦ ?_, fun h x hx ↦ ?_⟩⟩
  · obtain ⟨y₀⟩ := ‹Nonempty Y›
    exact h y₀ hx (fun _ ↦ y₀) tendsto_const_nhds
  · rw [mem_gLimsup_iff, TopologicalSpace.mem_seqSetLimsup_iff] at hx
    have hxCk : x ∈ TopologicalSpace.seqSetLimsup Ck := by
      rw [TopologicalSpace.mem_seqSetLimsup_iff]
      intro V hV
      refine (hx (univ ×ˢ V) (prod_mem_nhds univ_mem hV)).mono fun k ⟨⟨_, z⟩, hz, hzC⟩ ↦
        ⟨z, hz.2, hzC⟩
    exact h hxCk
  · obtain ⟨y₀⟩ := ‹Nonempty Y›
    refine h y₀ ?_
    rw [mem_gLimsup_iff, TopologicalSpace.mem_seqSetLimsup_iff]
    intro W hW
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
    rw [TopologicalSpace.mem_seqSetLimsup_iff] at hx
    exact (hx V hV).mono fun k ⟨z, hzV, hzC⟩ ↦ ⟨(y₀, z), hUV ⟨mem_of_mem_nhds hU, hzV⟩, hzC⟩

/-- Outer graphical and inner continuous convergence properties for non-strict and strict
inequality mappings. -/
theorem prop_ex_feas_mappings_ineq {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [FirstCountableTopology Y] [FirstCountableTopology X] {p : ℕ}
    {gk : ℕ → Fin p → X → Y → EReal} {g : Fin p → X → Y → EReal} :
    ((∀ i : Fin p, (fun q : X × Y ↦ g i q.1 q.2) ≤ eLiminf (fun k q ↦ gk k i q.1 q.2)) →
      ∀ y : Y, gLimsup (fun k ↦ ineqMap (gk k)) y ⊆ ineqMap g y) ∧
    ((∀ i : Fin p, hLimsup (fun k q ↦ gk k i q.1 q.2) ≤ fun q : X × Y ↦ g i q.1 q.2) →
      ∀ y : Y, strictIneqMap g y ⊆ cLiminf (fun k ↦ strictIneqMap (gk k)) y) := by
  refine ⟨fun h y x hx i ↦ ?_, fun h y x hx yk hyk ↦ ?_⟩
  · obtain ⟨φ, yk, xk, hφ, hyk, hxk, hmem⟩ := mem_gLimsup_iff_exists_subseq.mp hx
    have hle := le_eLiminf_iff_subseq.mp (h i) (x, y) φ (fun j ↦ (xk j, yk j)) hφ
      (hxk.prodMk_nhds hyk)
    have hzero : liminf (fun j ↦ gk (φ j) i (xk j) (yk j)) atTop ≤ (0 : EReal) :=
      liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
        obtain ⟨j, hj⟩ := eventually_atTop.mp hb
        exact (hj j le_rfl).trans (hmem j i)
    exact hle.trans hzero
  · have hlt : ∀ i : Fin p, ∀ᶠ k in atTop, gk k i x (yk k) < 0 := fun i ↦ by
      have hsup : limsup (fun k ↦ gk k i x (yk k)) atTop < (0 : EReal) :=
        (hLimsup_le_iff.mp (h i) (x, y) (fun k ↦ (x, yk k))
          (tendsto_const_nhds.prodMk_nhds hyk)).trans_lt (hx i)
      exact eventually_lt_of_limsup_lt hsup (by isBoundedDefault)
    have hev : ∀ᶠ k in atTop, x ∈ strictIneqMap (gk k) (yk k) :=
      eventually_all.mpr hlt
    exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
      ⟨fun _ ↦ x, tendsto_const_nhds, hev⟩

/-- Outer semicontinuity consequences for stationary interval, constant, and inequality
mappings. -/
theorem remark_stationary_osc {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] :
    (∀ {f g : Y → EReal}, LowerSemicontinuous f → UpperSemicontinuous g →
      IsOsc (intervalMap f g)) ∧
    (∀ {C : Set X}, IsClosed C → IsOsc (constMap Y C)) ∧
    (∀ {p : ℕ} {g : Fin p → X → Y → EReal},
      (∀ i : Fin p, LowerSemicontinuous (fun q : X × Y ↦ g i q.1 q.2)) →
      IsOsc (ineqMap g)) := by
  refine ⟨fun {f g} hf hg y yk hyk x hx ↦ ?_, fun {C} hC y yk _ x hx ↦ ?_,
      fun {p g} hg y yk hyk x hx i ↦ ?_⟩
  · obtain ⟨φ, xj, hφ, hxj, hmem⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hx
    have hfx : f y ≤ liminf (fun j ↦ f (yk (φ j))) atTop :=
      (hf.le_liminf y).trans ((hyk.comp hφ.tendsto_atTop).liminf_le_liminf_comp (u := f))
    have hgx : limsup (fun j ↦ g (yk (φ j))) atTop ≤ g y :=
      ((hyk.comp hφ.tendsto_atTop).limsup_comp_le_limsup (u := g)).trans (hg.limsup_le y)
    have h1 : liminf (fun j ↦ f (yk (φ j))) atTop ≤ (x : EReal) := by
      rw [← (EReal.tendsto_coe.mpr hxj).liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun j ↦ (hmem j).1)
        (by isBoundedDefault) (by isBoundedDefault)
    have h2 : (x : EReal) ≤ limsup (fun j ↦ g (yk (φ j))) atTop := by
      rw [← (EReal.tendsto_coe.mpr hxj).limsup_eq]
      exact limsup_le_limsup (Eventually.of_forall fun j ↦ (hmem j).2)
        (by isBoundedDefault) (by isBoundedDefault)
    exact ⟨hfx.trans h1, h2.trans hgx⟩
  · dsimp only [constMap] at hx ⊢
    rw [TopologicalSpace.seqSetLimsup_const, hC.closure_eq] at hx
    exact hx
  · by_contra hnot
    have hgt : (0 : EReal) < g i x y := lt_of_not_ge hnot
    have hW_open : IsOpen {q : X × Y | (0 : EReal) < g i q.1 q.2} :=
      isOpen_iff_mem_nhds.mpr fun q hq ↦ (hg i) q 0 hq
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (hW_open.mem_nhds hgt)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hyk.eventually hV)
    obtain ⟨k, hk, z, hzU, hzineq⟩ :=
      frequently_atTop.mp (TopologicalSpace.mem_seqSetLimsup_iff.mp hx U hU) K
    have hgt' : (0 : EReal) < g i z (yk k) := @hUV (z, yk k) ⟨hzU, hK k hk⟩
    exact absurd (hzineq i) hgt'.not_ge

/-! ### Compositions and Cartesian Products -/

/-- Composition $(\Phi_2 \circ \Phi_1)(x) = \bigcup_{y \in \Phi_1(x)} \Phi_2(y)$ of two
multifunctions. -/
def compMap {L N M : Type*} (Ψ₂ : N → Set M) (Ψ₁ : L → Set N) (x : L) : Set M :=
  ⋃ y ∈ Ψ₁ x, Ψ₂ y

lemma compMap_def {L N M : Type*} (Ψ₂ : N → Set M) (Ψ₁ : L → Set N) (x : L) :
    compMap Ψ₂ Ψ₁ x = ⋃ y ∈ Ψ₁ x, Ψ₂ y := rfl

@[simp, grind =]
lemma mem_compMap_iff {L N M : Type*} {Ψ₂ : N → Set M} {Ψ₁ : L → Set N} {x : L} {z : M} :
    z ∈ compMap Ψ₂ Ψ₁ x ↔ ∃ y ∈ Ψ₁ x, z ∈ Ψ₂ y := by
  simp [compMap]

/-- Outer graphical limit inclusion for the composition of two multifunction sequences when the
inner sequence is eventually locally bounded into a proper metric space. -/
theorem prop_l1_a {L N M : Type*}
    [TopologicalSpace L] [FirstCountableTopology L]
    [MetricSpace N] [ProperSpace N]
    [TopologicalSpace M] [FirstCountableTopology M]
    {Ψ₁k : ℕ → L → Set N} {Ψ₁ : L → Set N}
    {Ψ₂k : ℕ → N → Set M} {Ψ₂ : N → Set M}
    (h1 : ∀ x, gLimsup Ψ₁k x ⊆ Ψ₁ x) (helb1 : IsElb Ψ₁k)
    (h2 : ∀ y, gLimsup Ψ₂k y ⊆ Ψ₂ y) :
    ∀ x, gLimsup (fun k ↦ compMap (Ψ₂k k) (Ψ₁k k)) x ⊆ compMap Ψ₂ Ψ₁ x := by
  intro x z hz
  obtain ⟨φ, xk, zk, hφ, hxk, hzk, hmem⟩ := mem_gLimsup_iff_exists_subseq.mp hz
  choose yk hyk1 hyk2 using fun j ↦ mem_compMap_iff.mp (hmem j)
  obtain ⟨xk', hxk', hxk'_sub⟩ := extend_subseq_tendsto hφ hxk
  obtain ⟨N₀, hB⟩ := helb1 x xk' hxk'
  have hyk_range : ∀ j ≥ N₀, yk j ∈ ⋃ k ≥ N₀, Ψ₁k k (xk' k) := fun j hj ↦
    mem_iUnion₂.mpr ⟨φ j, hj.trans (hφ.id_le j), hxk'_sub j ▸ hyk1 j⟩
  obtain ⟨R, hR⟩ := hB.subset_closedBall (yk 0)
  have hcomp : IsCompact (Metric.closedBall (yk 0) R) := isCompact_closedBall (yk 0) R
  have hseq_sub : ∀ᶠ j in atTop, yk j ∈ Metric.closedBall (yk 0) R :=
    eventually_atTop.mpr ⟨N₀, fun j hj ↦ hR (hyk_range j hj)⟩
  obtain ⟨y, _, ψ, hψ, hyψ⟩ := hcomp.tendsto_subseq' hseq_sub.frequently
  have hφψ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hy_mem : y ∈ Ψ₁ x := h1 x (mem_gLimsup_iff_exists_subseq.mpr
    ⟨φ ∘ ψ, fun m ↦ xk (ψ m), fun m ↦ yk (ψ m), hφψ, hxk.comp hψ.tendsto_atTop, hyψ,
      fun m ↦ hyk1 (ψ m)⟩)
  have hz_mem : z ∈ Ψ₂ y := h2 y (mem_gLimsup_iff_exists_subseq.mpr
    ⟨φ ∘ ψ, fun m ↦ yk (ψ m), fun m ↦ zk (ψ m), hφψ, hyψ, hzk.comp hψ.tendsto_atTop,
      fun m ↦ hyk2 (ψ m)⟩)
  exact mem_compMap_iff.mpr ⟨y, hy_mem, hz_mem⟩

/-- Inner graphical limit inclusion $\Psi_2 \circ \Psi_1 \subseteq g\text{-}\liminf_k
(\Psi_2^k \circ \Psi_1^k)$ under $\Psi_1 \subseteq g\text{-}\liminf_k \Psi_1^k$ and
$\Psi_2 \subseteq c\text{-}\liminf_k \Psi_2^k$. -/
theorem prop_l1_b_repaired_g {L N M : Type*}
    [TopologicalSpace L] [FirstCountableTopology L]
    [TopologicalSpace N] [FirstCountableTopology N]
    [TopologicalSpace M] [FirstCountableTopology M]
    {Ψ₁k : ℕ → L → Set N} {Ψ₁ : L → Set N}
    {Ψ₂k : ℕ → N → Set M} {Ψ₂ : N → Set M}
    (h1 : ∀ x, Ψ₁ x ⊆ gLiminf Ψ₁k x) (h2 : ∀ y, Ψ₂ y ⊆ cLiminf Ψ₂k y) :
    ∀ x, compMap Ψ₂ Ψ₁ x ⊆ gLiminf (fun k ↦ compMap (Ψ₂k k) (Ψ₁k k)) x := by
  intro x z hz
  obtain ⟨y, hy1, hz2⟩ := mem_compMap_iff.mp hz
  obtain ⟨xk, yk, hxk, hyk, hev1⟩ := mem_gLiminf_iff_exists_seq.mp (h1 x hy1)
  have h2' := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp (h2 y hz2 yk hyk)
  obtain ⟨zk, hzk, hev2⟩ := h2'
  refine mem_gLiminf_iff_exists_seq.mpr ⟨xk, zk, hxk, hzk, (hev1.and hev2).mono fun k ⟨h1k, h2k⟩ ↦
    mem_compMap_iff.mpr ⟨yk k, h1k, h2k⟩⟩

/-- Inner continuous limit inclusion $\Psi_2 \circ \Psi_1 \subseteq c\text{-}\liminf_k
(\Psi_2^k \circ \Psi_1^k)$ under $\Psi_1 \subseteq c\text{-}\liminf_k \Psi_1^k$ and
$\Psi_2 \subseteq c\text{-}\liminf_k \Psi_2^k$. -/
theorem prop_l1_b_repaired_c {L N M : Type*}
    [TopologicalSpace L] [TopologicalSpace N] [FirstCountableTopology N]
    [TopologicalSpace M] [FirstCountableTopology M]
    {Ψ₁k : ℕ → L → Set N} {Ψ₁ : L → Set N}
    {Ψ₂k : ℕ → N → Set M} {Ψ₂ : N → Set M}
    (h1 : ∀ x, Ψ₁ x ⊆ cLiminf Ψ₁k x) (h2 : ∀ y, Ψ₂ y ⊆ cLiminf Ψ₂k y) :
    ∀ x, compMap Ψ₂ Ψ₁ x ⊆ cLiminf (fun k ↦ compMap (Ψ₂k k) (Ψ₁k k)) x := by
  intro x z hz xk hxk
  obtain ⟨y, hy1, hz2⟩ := mem_compMap_iff.mp hz
  obtain ⟨yk, hyk, hev1⟩ :=
    TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp (h1 x hy1 xk hxk)
  obtain ⟨zk, hzk, hev2⟩ :=
    TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp (h2 y hz2 yk hyk)
  exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
    ⟨zk, hzk, (hev1.and hev2).mono fun k ⟨h1k, h2k⟩ ↦ mem_compMap_iff.mpr ⟨yk k, h1k, h2k⟩⟩

/-- Graphical convergence $\Psi_2^k \circ \Psi_1^k \xrightarrow{g} \Psi_2 \circ \Psi_1$ when
$\Psi_1^k \xrightarrow{g} \Psi_1$ is eventually locally bounded and
$\Psi_2^k \xrightarrow{c} \Psi_2$. -/
theorem prop_l1_c_repaired_g {L N M : Type*}
    [TopologicalSpace L] [FirstCountableTopology L]
    [MetricSpace N] [ProperSpace N]
    [TopologicalSpace M] [FirstCountableTopology M]
    {Ψ₁k : ℕ → L → Set N} {Ψ₁ : L → Set N}
    {Ψ₂k : ℕ → N → Set M} {Ψ₂ : N → Set M}
    (h1 : TendstoGraph Ψ₁k Ψ₁) (helb1 : IsElb Ψ₁k) (h2 : TendstoContMap Ψ₂k Ψ₂) :
    TendstoGraph (fun k ↦ compMap (Ψ₂k k) (Ψ₁k k)) (compMap Ψ₂ Ψ₁) := by
  have hc2 := tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset.mp h2
  have hsup : ∀ x, gLimsup (fun k ↦ compMap (Ψ₂k k) (Ψ₁k k)) x ⊆ compMap Ψ₂ Ψ₁ x :=
    prop_l1_a (fun x ↦ (h1.2 x).symm.subset) helb1 hc2.2
  have hinf : ∀ x, compMap Ψ₂ Ψ₁ x ⊆ gLiminf (fun k ↦ compMap (Ψ₂k k) (Ψ₁k k)) x :=
    prop_l1_b_repaired_g (fun x ↦ (h1.1 x).symm.subset) hc2.1
  refine ⟨fun x ↦ subset_antisymm ?_ (hinf x), fun x ↦ subset_antisymm ?_ (hsup x)⟩
  · exact (gLiminf_subset_gLimsup _ x).trans (hsup x)
  · exact (hinf x).trans (gLiminf_subset_gLimsup _ x)

/-- Continuous convergence $\Psi_2^k \circ \Psi_1^k \xrightarrow{c} \Psi_2 \circ \Psi_1$ when
$\Psi_1^k \xrightarrow{c} \Psi_1$ is eventually locally bounded and
$\Psi_2^k \xrightarrow{c} \Psi_2$. -/
theorem prop_l1_c_repaired_c {L N M : Type*}
    [TopologicalSpace L] [FirstCountableTopology L]
    [MetricSpace N] [ProperSpace N]
    [TopologicalSpace M] [FirstCountableTopology M]
    {Ψ₁k : ℕ → L → Set N} {Ψ₁ : L → Set N}
    {Ψ₂k : ℕ → N → Set M} {Ψ₂ : N → Set M}
    (h1 : TendstoContMap Ψ₁k Ψ₁) (helb1 : IsElb Ψ₁k) (h2 : TendstoContMap Ψ₂k Ψ₂) :
    TendstoContMap (fun k ↦ compMap (Ψ₂k k) (Ψ₁k k)) (compMap Ψ₂ Ψ₁) := by
  have hc1 := tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset.mp h1
  have hc2 := tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset.mp h2
  rw [tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset]
  exact ⟨prop_l1_b_repaired_c hc1.1 hc2.1, prop_l1_a hc1.2 helb1 hc2.2⟩

/-- Image convergence $\bigcup_{y \in C_k} \Psi_2^k(y) \to \bigcup_{y \in C} \Psi_2(y)$ (and in
particular $\Psi_2(C_k) \to \Psi_2(C)$ when $\Psi_2$ is sequentially continuous) when $C_k \to C$
in the Painlevé–Kuratowski sense with $\{C_k\}$ eventually bounded and
$\Psi_2^k \xrightarrow{c} \Psi_2$. -/
theorem remark_image_tendstoPK {N M : Type*}
    [MetricSpace N] [ProperSpace N]
    [TopologicalSpace M] [FirstCountableTopology M]
    {Ck : ℕ → Set N} {C : Set N}
    {Ψ₂k : ℕ → N → Set M} {Ψ₂ : N → Set M}
    (hC : TendstoPK Ck C) (hbdd : IsEventuallyBounded Ck) (h2 : TendstoContMap Ψ₂k Ψ₂) :
    TendstoPK (fun k ↦ ⋃ y ∈ Ck k, Ψ₂k k y) (⋃ y ∈ C, Ψ₂ y) := by
  have h1 : TendstoContMap (fun k ↦ constMap Unit (Ck k)) (constMap Unit C) :=
    fun _ _ _ ↦ hC
  have helb1 : IsElb (fun k ↦ constMap Unit (Ck k)) := fun _ _ _ ↦ hbdd
  exact prop_l1_c_repaired_c h1 helb1 h2 () (fun _ ↦ ()) tendsto_const_nhds

/-- Counterexample witness on $\mathbb{R}$ showing that graphical convergence (even with proper,
nonempty-valued, compact-valued, eventually uniformly bounded stationary multifunctions) of
$\{\Psi_1^k\}$ and continuous convergence of $\{\Psi_2^k\}$ do not imply the inner continuous limit
inclusion $\Psi_2 \circ \Psi_1 \subseteq c\text{-}\liminf_k (\Psi_2^k \circ \Psi_1^k)$ or
continuous convergence of $\Psi_2^k \circ \Psi_1^k$ to $\Psi_2 \circ \Psi_1$. -/
theorem prop_l1_bc_counterexample :
    ∃ (Ψ₁k : ℕ → ℝ → Set ℝ) (Ψ₁ : ℝ → Set ℝ) (Ψ₂k : ℕ → ℝ → Set ℝ) (Ψ₂ : ℝ → Set ℝ),
      (∀ k, IsNonemptyValued (Ψ₁k k)) ∧ IsProperMap Ψ₁ ∧
      IsNonemptyValued Ψ₁ ∧ IsCompactValued Ψ₁ ∧
      (∀ k, IsNonemptyValued (Ψ₂k k)) ∧ IsProperMap Ψ₂ ∧
      IsNonemptyValued Ψ₂ ∧ IsCompactValued Ψ₂ ∧
      IsEub Ψ₁k ∧ IsElb Ψ₁k ∧ TendstoGraph Ψ₁k Ψ₁ ∧ TendstoContMap Ψ₂k Ψ₂ ∧
      ¬ (∀ x, compMap Ψ₂ Ψ₁ x ⊆ cLiminf (fun k ↦ compMap (Ψ₂k k) (Ψ₁k k)) x) ∧
      ¬ TendstoContMap (fun k ↦ compMap (Ψ₂k k) (Ψ₁k k)) (compMap Ψ₂ Ψ₁) := by
  let Ψ₁ : ℝ → Set ℝ := fun x ↦ if x = 0 then {0, 1} else {0}
  let Ψ₂ : ℝ → Set ℝ := fun y ↦ {y}
  have hne1 : IsNonemptyValued Ψ₁ := fun x ↦ by
    dsimp [Ψ₁]; split_ifs <;> exact ⟨0, by simp⟩
  have hcomp1 : IsCompactValued Ψ₁ := fun x ↦ by
    dsimp [Ψ₁]
    split_ifs
    · exact (isCompact_singleton (x := (1 : ℝ))).insert 0
    · exact isCompact_singleton
  have hne2 : IsNonemptyValued Ψ₂ := fun y ↦ ⟨y, rfl⟩
  have hcomp2 : IsCompactValued Ψ₂ := fun _ ↦ isCompact_singleton
  have heub1 : IsEub (fun _ : ℕ ↦ Ψ₁) := by
    refine ⟨0, (Metric.isBounded_Icc (0 : ℝ) 1).subset ?_⟩
    rintro y hy
    obtain ⟨_, -, hyx⟩ := mem_iUnion₂.mp hy
    obtain ⟨x, hyk⟩ := mem_iUnion.mp hyx
    dsimp [Ψ₁] at hyk
    split_ifs at hyk <;> simp only [mem_insert_iff, mem_singleton_iff] at hyk <;>
      rcases hyk with rfl | rfl <;> norm_num
  refine ⟨fun _ ↦ Ψ₁, Ψ₁, fun _ ↦ Ψ₂, Ψ₂, fun _ ↦ hne1, ⟨0, hne1 0⟩, hne1, hcomp1,
    fun _ ↦ hne2, ⟨0, hne2 0⟩, hne2, hcomp2, heub1, heub1.isElb, ?_, ?_, ?_, ?_⟩
  · have hclosed : IsClosed (graphMap Ψ₁) := by
      have heq : graphMap Ψ₁ = ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) ∪ {((0 : ℝ), (1 : ℝ))} := by
        ext ⟨x, y⟩
        simp only [mem_graphMap_iff, Ψ₁, mem_union, mem_prod, mem_univ, true_and,
          mem_singleton_iff, Prod.mk.injEq]
        split_ifs with hx
        · subst hx; simp
        · exact ⟨fun hy ↦ Or.inl hy, fun h ↦ h.elim id fun ⟨h0, _⟩ ↦ (hx h0).elim⟩
      rw [heq]
      exact (isClosed_univ.prod isClosed_singleton).union isClosed_singleton
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · ext y
      rw [mem_gLiminf_iff, TopologicalSpace.seqSetLiminf_const, hclosed.closure_eq,
        mem_graphMap_iff]
    · ext y
      rw [mem_gLimsup_iff, TopologicalSpace.seqSetLimsup_const, hclosed.closure_eq,
        mem_graphMap_iff]
  · intro y yk hyk
    have heq_const : ∀ z, (z ∈ TopologicalSpace.seqSetLimsup (fun k ↦ Ψ₂ (yk k)) ↔ z = y) ∧
        (z ∈ TopologicalSpace.seqSetLiminf (fun k ↦ Ψ₂ (yk k)) ↔ z = y) := fun z ↦ by
      refine ⟨?_, ?_⟩
      · rw [TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq]
        refine ⟨fun ⟨φ, zj, hφ, hzj, hmem⟩ ↦ ?_, fun hz ↦ ?_⟩
        · have heq : zj = fun j ↦ yk (φ j) := funext fun j ↦ by simpa [Ψ₂] using hmem j
          rw [heq] at hzj
          exact tendsto_nhds_unique hzj (hyk.comp hφ.tendsto_atTop)
        · subst hz
          exact ⟨id, yk, strictMono_id, hyk, fun _ ↦ rfl⟩
      · rw [TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto]
        refine ⟨fun ⟨zk, hzk, hev⟩ ↦ ?_, fun hz ↦ ?_⟩
        · have hev_eq : ∀ᶠ k in atTop, zk k = yk k := hev.mono fun k hk ↦ by simpa [Ψ₂] using hk
          exact tendsto_nhds_unique hzk (hyk.congr' (EventuallyEq.symm hev_eq))
        · subst hz
          exact ⟨yk, hyk, Eventually.of_forall fun _ ↦ rfl⟩
    refine ⟨?_, ?_⟩
    · ext z; exact (heq_const z).1
    · ext z; exact (heq_const z).2
  · intro hsub
    have h1_mem : (1 : ℝ) ∈ compMap Ψ₂ Ψ₁ 0 := mem_compMap_iff.mpr ⟨1, by simp [Ψ₁], rfl⟩
    have hc := hsub 0 h1_mem (fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨zk, hzk, hev⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hc
    have hev0 : ∀ᶠ k in atTop, zk k = 0 := hev.mono fun k hk ↦ by
      have hk_ne : (1 / ((k : ℝ) + 1)) ≠ 0 := by positivity
      obtain ⟨y, hy1, hy2⟩ := mem_compMap_iff.mp hk
      simp only [Ψ₁, hk_ne, ↓reduceIte, mem_singleton_iff] at hy1
      subst hy1
      simpa [Ψ₂] using hy2
    have h01 : (0 : ℝ) = 1 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' (EventuallyEq.symm hev0)) hzk
    norm_num at h01
  · intro hcont
    have h1_mem : (1 : ℝ) ∈ compMap Ψ₂ Ψ₁ 0 := mem_compMap_iff.mpr ⟨1, by simp [Ψ₁], rfl⟩
    have hpk := (hcont 0 (fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
      tendsto_one_div_add_atTop_nhds_zero_nat).2
    have hc : (1 : ℝ) ∈ TopologicalSpace.seqSetLiminf
        (fun k ↦ compMap Ψ₂ Ψ₁ (1 / ((k : ℝ) + 1))) := by
      rw [hpk]; exact h1_mem
    obtain ⟨zk, hzk, hev⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hc
    have hev0 : ∀ᶠ k in atTop, zk k = 0 := hev.mono fun k hk ↦ by
      have hk_ne : (1 / ((k : ℝ) + 1)) ≠ 0 := by positivity
      obtain ⟨y, hy1, hy2⟩ := mem_compMap_iff.mp hk
      simp only [Ψ₁, hk_ne, ↓reduceIte, mem_singleton_iff] at hy1
      subst hy1
      simpa [Ψ₂] using hy2
    have h01 : (0 : ℝ) = 1 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' (EventuallyEq.symm hev0)) hzk
    norm_num at h01

/-- Finite Cartesian product multifunction
$\Psi(x) = \{y : \mathrm{Fin}\,M \to N \mid \forall m,\; y(m) \in \Phi_m(x)\}$. -/
def prodMap {L N : Type*} {M : ℕ} (Φ : Fin M → L → Set N) (x : L) : Set (Fin M → N) :=
  {y | ∀ m : Fin M, y m ∈ Φ m x}

lemma prodMap_def {L N : Type*} {M : ℕ} (Φ : Fin M → L → Set N) (x : L) :
    prodMap Φ x = {y | ∀ m : Fin M, y m ∈ Φ m x} := rfl

@[simp, grind =]
lemma mem_prodMap_iff {L N : Type*} {M : ℕ} {Φ : Fin M → L → Set N} {x : L}
    {y : Fin M → N} :
    y ∈ prodMap Φ x ↔ ∀ m : Fin M, y m ∈ Φ m x := Iff.rfl

/-- Outer graphical limit inclusion for finite Cartesian products of multifunctions. -/
theorem prop_l2_a {L N : Type*} {M : ℕ}
    [TopologicalSpace L] [FirstCountableTopology L]
    [TopologicalSpace N] [FirstCountableTopology N]
    {Φk : ℕ → Fin M → L → Set N} {Φ : Fin M → L → Set N}
    (hsup : ∀ m : Fin M, ∀ x : L, gLimsup (fun k ↦ Φk k m) x ⊆ Φ m x) :
    ∀ x : L, gLimsup (fun k ↦ prodMap (Φk k)) x ⊆ prodMap Φ x := by
  intro x y hy m
  obtain ⟨φ, xk, yk, hφ, hxk, hyk, hmem⟩ := mem_gLimsup_iff_exists_subseq.mp hy
  refine hsup m x (mem_gLimsup_iff_exists_subseq.mpr
    ⟨φ, xk, fun j ↦ yk j m, hφ, hxk, (tendsto_pi_nhds.mp hyk) m, fun j ↦ hmem j m⟩)

/-- Inner graphical limit inclusion for finite Cartesian products when the initial factor satisfies
$\Phi_0 \subseteq g\text{-}\liminf_k \Phi_0^k$ and all remaining factors satisfy
$\Phi_m \subseteq c\text{-}\liminf_k \Phi_m^k$. -/
theorem prop_l2_b {L N : Type*} {M : ℕ}
    [TopologicalSpace L] [FirstCountableTopology L]
    [TopologicalSpace N] [FirstCountableTopology N]
    {Φk : ℕ → Fin (M + 1) → L → Set N} {Φ : Fin (M + 1) → L → Set N}
    (h0 : ∀ x : L, Φ 0 x ⊆ gLiminf (fun k ↦ Φk k 0) x)
    (hm : ∀ m : Fin M, ∀ x : L, Φ m.succ x ⊆ cLiminf (fun k ↦ Φk k m.succ) x) :
    ∀ x : L, prodMap Φ x ⊆ gLiminf (fun k ↦ prodMap (Φk k)) x := by
  intro x y hy
  obtain ⟨xk, y0k, hxk, hy0k, hev0⟩ := mem_gLiminf_iff_exists_seq.mp (h0 x (hy 0))
  have hsucc : ∀ m : Fin M,
      ∃ ymk : ℕ → N, Tendsto ymk atTop (𝓝 (y m.succ)) ∧
        ∀ᶠ k in atTop, ymk k ∈ Φk k m.succ (xk k) := fun m ↦
    TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp
      (hm m x (hy m.succ) xk hxk)
  choose ymk hymk hevm using hsucc
  let yk : ℕ → Fin (M + 1) → N := fun k i ↦ Fin.cases (y0k k) (fun m ↦ ymk m k) i
  have hyk_tendsto : Tendsto yk atTop (𝓝 y) := by
    rw [tendsto_pi_nhds]
    intro i
    refine Fin.cases ?_ (fun m ↦ ?_) i
    · simpa [yk] using hy0k
    · simpa [yk] using hymk m
  have hev_all : ∀ᶠ k in atTop, yk k ∈ prodMap (Φk k) (xk k) := by
    have hev_m : ∀ᶠ k in atTop, ∀ m : Fin M, ymk m k ∈ Φk k m.succ (xk k) :=
      eventually_all.mpr hevm
    filter_upwards [hev0, hev_m] with k hk0 hkm i
    refine Fin.cases ?_ (fun m ↦ ?_) i
    · simpa [yk] using hk0
    · simpa [yk] using hkm m
  exact mem_gLiminf_iff_exists_seq.mpr ⟨xk, yk, hxk, hyk_tendsto, hev_all⟩

/-- Graphical convergence of a finite Cartesian product of multifunctions when the initial factor
converges graphically and all remaining factors converge continuously. -/
theorem prop_l2_c_repaired_g {L N : Type*} {M : ℕ}
    [TopologicalSpace L] [FirstCountableTopology L]
    [TopologicalSpace N] [FirstCountableTopology N]
    {Φk : ℕ → Fin (M + 1) → L → Set N} {Φ : Fin (M + 1) → L → Set N}
    (h0 : TendstoGraph (fun k ↦ Φk k 0) (Φ 0))
    (hm : ∀ m : Fin M, TendstoContMap (fun k ↦ Φk k m.succ) (Φ m.succ)) :
    TendstoGraph (fun k ↦ prodMap (Φk k)) (prodMap Φ) := by
  have hsup : ∀ x, gLimsup (fun k ↦ prodMap (Φk k)) x ⊆ prodMap Φ x := by
    refine prop_l2_a fun i x ↦ ?_
    refine Fin.cases ?_ (fun m ↦ ?_) i
    · exact (h0.2 x).symm.subset
    · exact (tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset.mp (hm m)).2 x
  have hinf : ∀ x, prodMap Φ x ⊆ gLiminf (fun k ↦ prodMap (Φk k)) x :=
    prop_l2_b (fun x ↦ (h0.1 x).symm.subset)
      fun m ↦ (tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset.mp (hm m)).1
  refine ⟨fun x ↦ subset_antisymm ?_ (hinf x), fun x ↦ subset_antisymm ?_ (hsup x)⟩
  · exact (gLiminf_subset_gLimsup _ x).trans (hsup x)
  · exact (hinf x).trans (gLiminf_subset_gLimsup _ x)

/-- Continuous convergence of a finite Cartesian product of multifunctions when every factor
converges continuously. -/
theorem prop_l2_c_repaired_c {L N : Type*} {M : ℕ}
    [TopologicalSpace L] [FirstCountableTopology L]
    [TopologicalSpace N] [FirstCountableTopology N]
    {Φk : ℕ → Fin M → L → Set N} {Φ : Fin M → L → Set N}
    (hm : ∀ m : Fin M, TendstoContMap (fun k ↦ Φk k m) (Φ m)) :
    TendstoContMap (fun k ↦ prodMap (Φk k)) (prodMap Φ) := by
  rw [tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset]
  refine ⟨fun x y hy xk hxk ↦ ?_, prop_l2_a fun m ↦
    (tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset.mp (hm m)).2⟩
  have hcomp : ∀ m : Fin M, ∃ ymk : ℕ → N, Tendsto ymk atTop (𝓝 (y m)) ∧
      ∀ᶠ k in atTop, ymk k ∈ Φk k m (xk k) := fun m ↦
    TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp
      ((tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset.mp (hm m)).1 x (hy m) xk hxk)
  choose ymk hymk hevm using hcomp
  exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
    ⟨fun k m ↦ ymk m k, tendsto_pi_nhds.mpr hymk,
      (eventually_all.mpr hevm).mono fun k hk m ↦ hk m⟩

/-- Painlevé–Kuratowski convergence of finite Cartesian products of sets: if $C_m^k \to C_m$ for
every $m \in \mathrm{Fin}\,M$, then $\prod_m C_m^k \to \prod_m C_m$. -/
theorem remark_prod_tendstoPK {N : Type*} {M : ℕ}
    [TopologicalSpace N] [FirstCountableTopology N]
    {Ck : ℕ → Fin M → Set N} {C : Fin M → Set N}
    (hC : ∀ m : Fin M, TendstoPK (fun k ↦ Ck k m) (C m)) :
    TendstoPK (fun k ↦ Set.pi Set.univ (Ck k)) (Set.pi Set.univ C) := by
  have hm : ∀ m : Fin M, TendstoContMap (fun k ↦ constMap Unit (Ck k m)) (constMap Unit (C m)) :=
    fun m _ _ _ ↦ hC m
  have hprod := prop_l2_c_repaired_c hm () (fun _ ↦ ()) tendsto_const_nhds
  have heq : (fun k ↦ prodMap (fun m ↦ constMap Unit (Ck k m)) ()) =
      fun k ↦ Set.pi Set.univ (Ck k) := by
    funext k; ext y; simp [prodMap]
  have heq0 : prodMap (fun m ↦ constMap Unit (C m)) () = Set.pi Set.univ C := by
    ext y; simp [prodMap]
  rwa [heq, heq0] at hprod

/-- Counterexample witness on $\mathbb{R}$ showing that when $\Phi_0^k \xrightarrow{g} \Phi_0$ and
$\Phi_1^k \xrightarrow{c} \Phi_1$ (with proper, nonempty-valued, compact-valued, eventually
uniformly bounded factors), the Cartesian product $\Phi_0^k \times \Phi_1^k$ need not converge
continuously to $\Phi_0 \times \Phi_1$. -/
theorem prop_l2_c_counterexample :
    ∃ (Φk : ℕ → Fin 2 → ℝ → Set ℝ) (Φ : Fin 2 → ℝ → Set ℝ),
      (∀ k i, IsNonemptyValued (Φk k i)) ∧
      (∀ i, IsProperMap (Φ i)) ∧
      (∀ i, IsNonemptyValued (Φ i)) ∧
      (∀ i, IsCompactValued (Φ i)) ∧
      (∀ i, IsEub (fun k ↦ Φk k i)) ∧
      TendstoGraph (fun k ↦ Φk k 0) (Φ 0) ∧
      TendstoContMap (fun k ↦ Φk k 1) (Φ 1) ∧
      ¬ TendstoContMap (fun k ↦ prodMap (Φk k)) (prodMap Φ) := by
  let Φ₀ : ℝ → Set ℝ := fun x ↦ if x = 0 then {0, 1} else {0}
  let Φ₁ : ℝ → Set ℝ := fun _ ↦ {0}
  let Φ : Fin 2 → ℝ → Set ℝ := fun i ↦ if i = 0 then Φ₀ else Φ₁
  have hne : ∀ i : Fin 2, IsNonemptyValued (Φ i) := fun i x ↦ by
    fin_cases i <;> dsimp [Φ, Φ₀, Φ₁]
    · split_ifs <;> exact ⟨0, by simp⟩
    · exact ⟨0, rfl⟩
  have hcomp : ∀ i : Fin 2, IsCompactValued (Φ i) := fun i x ↦ by
    fin_cases i <;> dsimp [Φ, Φ₀, Φ₁]
    · split_ifs
      · exact (isCompact_singleton (x := (1 : ℝ))).insert 0
      · exact isCompact_singleton
    · exact isCompact_singleton
  have heub : ∀ i : Fin 2, IsEub (fun _ : ℕ ↦ Φ i) := fun i ↦ by
    refine ⟨0, (Metric.isBounded_Icc (0 : ℝ) 1).subset ?_⟩
    rintro y hy
    obtain ⟨_, -, hyx⟩ := mem_iUnion₂.mp hy
    obtain ⟨x, hyk⟩ := mem_iUnion.mp hyx
    fin_cases i <;> dsimp [Φ, Φ₀, Φ₁] at hyk
    · split_ifs at hyk <;> simp only [mem_insert_iff, mem_singleton_iff] at hyk <;>
        rcases hyk with rfl | rfl <;> norm_num
    · rw [mem_singleton_iff] at hyk; subst hyk; norm_num
  refine ⟨fun _ ↦ Φ, Φ, fun _ ↦ hne, fun i ↦ ⟨0, hne i 0⟩, hne, hcomp, heub, ?_, ?_, ?_⟩
  · have hclosed : IsClosed (graphMap Φ₀) := by
      have heq : graphMap Φ₀ = ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) ∪ {((0 : ℝ), (1 : ℝ))} := by
        ext ⟨x, y⟩
        simp only [mem_graphMap_iff, Φ₀, mem_union, mem_prod, mem_univ, true_and,
          mem_singleton_iff, Prod.mk.injEq]
        split_ifs with hx
        · subst hx; simp
        · exact ⟨fun hy ↦ Or.inl hy, fun h ↦ h.elim id fun ⟨h0, _⟩ ↦ (hx h0).elim⟩
      rw [heq]
      exact (isClosed_univ.prod isClosed_singleton).union isClosed_singleton
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · ext y
      dsimp [Φ]
      rw [mem_gLiminf_iff, TopologicalSpace.seqSetLiminf_const, hclosed.closure_eq,
        mem_graphMap_iff]
    · ext y
      dsimp [Φ]
      rw [mem_gLimsup_iff, TopologicalSpace.seqSetLimsup_const, hclosed.closure_eq,
        mem_graphMap_iff]
  · intro y yk _
    refine ⟨?_, ?_⟩ <;> · ext z; simp [Φ, Φ₁, TopologicalSpace.seqSetLimsup_const,
      TopologicalSpace.seqSetLiminf_const]
  · intro hcont
    let target : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have hmem : target ∈ prodMap Φ 0 := fun i ↦ by
      fin_cases i <;> simp [target, Φ, Φ₀, Φ₁]
    have hpk := (hcont 0 (fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
      tendsto_one_div_add_atTop_nhds_zero_nat).2
    have hlim : target ∈ TopologicalSpace.seqSetLiminf
        (fun k ↦ prodMap Φ (1 / ((k : ℝ) + 1))) := by
      rw [hpk]; exact hmem
    obtain ⟨zk, hzk, hev⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hlim
    have hzk0 : ∀ᶠ k in atTop, zk k 0 = 0 := hev.mono fun k hk ↦ by
      have hk_ne : (1 / ((k : ℝ) + 1)) ≠ 0 := by positivity
      have hk0 : zk k 0 ∈ Φ 0 (1 / ((k : ℝ) + 1)) := (mem_prodMap_iff.mp hk) 0
      dsimp [Φ, Φ₀] at hk0
      split_ifs at hk0 with h0
      · exact absurd h0 hk_ne
      · exact hk0
    have hlim0 : Tendsto (fun k ↦ zk k 0) atTop (𝓝 1) := by
      simpa [target] using (tendsto_pi_nhds.mp hzk) 0
    have h01 : (0 : ℝ) = 1 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' (EventuallyEq.symm hzk0)) hlim0
    norm_num at h01

/-! ### Boundedness and Empty-Fiber Properties -/

/-- Local and uniform boundedness, nonempty compact outer limits, and eventual fiber emptiness for
eventually bounded multifunction sequences into proper metric spaces. -/
theorem prop_elb_cont {Y X : Type*}
    [TopologicalSpace Y] [FirstCountableTopology Y]
    [MetricSpace X] [ProperSpace X]
    {Ψk : ℕ → Y → Set X} {Ψ : Y → Set X} :
    (IsElb Ψk → (∀ y, Ψ y ⊆ cLiminf Ψk y) →
      ∀ y, ∃ V ∈ 𝓝 y, Bornology.IsBounded (⋃ z ∈ V, Ψ z)) ∧
    (IsSelb Ψk → ∀ y : Y, ∀ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) →
      (TopologicalSpace.seqSetLimsup (fun k ↦ Ψk k (yk k))).Nonempty ∧
        IsCompact (TopologicalSpace.seqSetLimsup (fun k ↦ Ψk k (yk k)))) ∧
    ((∀ y, gLimsup Ψk y ⊆ Ψ y) → IsElb Ψk → ∀ y, Ψ y = ∅ →
      ∀ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) → IsEventuallyEmptyValuedSeq (fun k ↦ Ψk k (yk k))) ∧
    (IsEub Ψk → (∀ y, Ψ y ⊆ gLiminf Ψk y) →
      Bornology.IsBounded (⋃ y : Y, Ψ y)) := by
  refine ⟨fun helb hinf y ↦ ?_, fun hselb y yk hyk ↦ ?_, fun hsup helb y hy yk hyk ↦ ?_,
      fun heub hinf ↦ ?_⟩
  · obtain ⟨V, hV, N₀, hB⟩ := isElb_iff_exists_nhds.mp helb y
    refine ⟨V, hV, hB.closure.subset ?_⟩
    rintro x hx
    obtain ⟨z, hzV, hxz⟩ := mem_iUnion₂.mp hx
    have hmem : x ∈ TopologicalSpace.seqSetLiminf (fun k ↦ Ψk k z) :=
      hinf z hxz (fun _ ↦ z) tendsto_const_nhds
    obtain ⟨xk, hxk, hev⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hmem
    rw [mem_closure_iff_nhds]
    intro W hW
    obtain ⟨k, hk, hxkW, hxkmem⟩ := (eventually_ge_atTop N₀ |>.and
      ((hxk.eventually hW).and hev)).exists
    exact ⟨xk k, hxkW, mem_iUnion₂.mpr ⟨k, hk, mem_iUnion₂.mpr ⟨z, hzV, hxkmem⟩⟩⟩
  · exact (isCompact_and_nonempty_seqSetLimsup_of_stronglyEventuallyBounded (hselb y yk hyk)).1
  · have hsub : TopologicalSpace.seqSetLimsup (fun k ↦ Ψk k (yk k)) ⊆ Ψ y :=
      (seqSetLimsup_subset_gLimsup Ψk hyk).trans (hsup y)
    rw [hy, subset_empty_iff] at hsub
    obtain ⟨N₁, hB⟩ := helb y yk hyk
    rcases (univ : Set X).eq_empty_or_nonempty with hemp | ⟨x₀, _⟩
    · refine ⟨0, fun k _ ↦ eq_empty_iff_forall_notMem.mpr fun x _ ↦ ?_⟩
      exfalso; have := hemp.subset (mem_univ x); exact this
    obtain ⟨ρ, hρ⟩ := hB.subset_closedBall x₀
    let ρ' : ℝ := max ρ 1
    have hρ' : 0 < ρ' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨N₂, hN₂⟩ := (seqSetLimsup_eq_empty_iff_forall_closedBall_eventually_disjoint
      x₀).mp hsub ρ' hρ'
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    have hxb : x ∈ Metric.closedBall x₀ ρ' :=
      Metric.closedBall_subset_closedBall (le_max_left ρ 1)
        (hρ (mem_iUnion₂.mpr ⟨k, (le_max_left N₁ N₂).trans hk, hx⟩))
    have hxempty : x ∈ Ψk k (yk k) ∩ Metric.closedBall x₀ ρ' := ⟨hx, hxb⟩
    rw [hN₂ k ((le_max_right N₁ N₂).trans hk)] at hxempty
    exact hxempty
  · obtain ⟨N, hB⟩ := heub
    refine hB.closure.subset ?_
    rintro x hx
    obtain ⟨y, hy⟩ := mem_iUnion.mp hx
    obtain ⟨yk, xk, _, hxk, hev⟩ := mem_gLiminf_iff_exists_seq.mp (hinf y hy)
    rw [mem_closure_iff_nhds]
    intro W hW
    obtain ⟨k, hk, hxkW, hxkmem⟩ := (eventually_ge_atTop N |>.and
      ((hxk.eventually hW).and hev)).exists
    exact ⟨xk k, hxkW, mem_iUnion₂.mpr ⟨k, hk, mem_iUnion.mpr ⟨yk k, hxkmem⟩⟩⟩

/-- Eventual local boundedness, eventual uniform boundedness, and strong eventual local boundedness
inherited by approximate solution mappings $\{S^k\}$ from $\{\Phi^k\}$. -/
theorem prop_elb_cont1 {Y X : Type*}
    [TopologicalSpace Y] [MetricSpace X] [ProperSpace X]
    {uk : ℕ → X → Y → EReal} {Φk : ℕ → Y → Set X} :
    (IsElb Φk → IsElb (fun k ↦ solMap (uk k) (Φk k))) ∧
    (IsEub Φk → IsEub (fun k ↦ solMap (uk k) (Φk k))) ∧
    (IsSelb Φk → (∀ k : ℕ, IsClosedValued (Φk k)) →
      (∀ k : ℕ, ∀ y : Y, UpperSemicontinuous (fun x ↦ uk k x y)) →
      IsSelb (fun k ↦ solMap (uk k) (Φk k))) := by
  refine ⟨fun helb y yk hyk ↦ ?_, fun heub ↦ ?_, fun hselb hclosed husc y yk hyk ↦ ?_⟩
  · obtain ⟨N, hB⟩ := helb y yk hyk
    refine ⟨N, hB.subset ?_⟩
    rintro x hx
    obtain ⟨k, hk, hxS⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨k, hk, (solMap_subset (uk k) (Φk k) (yk k)) hxS⟩
  · obtain ⟨N, hB⟩ := heub
    refine ⟨N, hB.subset ?_⟩
    rintro x hx
    obtain ⟨k, hk, hx'⟩ := mem_iUnion₂.mp hx
    obtain ⟨y, hyS⟩ := mem_iUnion.mp hx'
    exact mem_iUnion₂.mpr ⟨k, hk, mem_iUnion.mpr ⟨y, (solMap_subset (uk k) (Φk k) y) hyS⟩⟩
  · refine ⟨?_, fun j ↦ ?_⟩
    · obtain ⟨N, hB⟩ := (hselb y yk hyk).1
      refine ⟨N, hB.subset ?_⟩
      rintro x hx
      obtain ⟨k, hk, hxS⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨k, hk, (solMap_subset (uk k) (Φk k) (yk k)) hxS⟩
    · obtain ⟨N, hB⟩ := (hselb y yk hyk).1
      have hne_tail : ∃ k ≥ max N j, (Φk k (yk k)).Nonempty := by
        obtain ⟨x, hx⟩ := (hselb y yk hyk).2 (max N j)
        obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
        exact ⟨k, hk, ⟨x, hxk⟩⟩
      obtain ⟨k, hk, hne⟩ := hne_tail
      have hkN : N ≤ k := (le_max_left N j).trans hk
      have hkj : j ≤ k := (le_max_right N j).trans hk
      have hsub_B : Φk k (yk k) ⊆ ⋃ m ≥ N, Φk m (yk m) := fun z hz ↦
        mem_iUnion₂.mpr ⟨k, hkN, hz⟩
      obtain ⟨R, hR⟩ := hB.subset_closedBall hne.some
      have hcomp : IsCompact (Φk k (yk k)) :=
        (isCompact_closedBall hne.some R).of_isClosed_subset (hclosed k (yk k))
          (hsub_B.trans hR)
      obtain ⟨x, hxS⟩ := exists_mem_solMap_of_isCompact_of_usc hcomp hne (husc k (yk k))
      exact ⟨x, mem_iUnion₂.mpr ⟨k, hkj, hxS⟩⟩

end Papers.arxiv_2608_25789
