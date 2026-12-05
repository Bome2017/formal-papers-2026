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

public import Papers.arxiv_2608_25789.MainStability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Counterexamples and Sharpness Witnesses for Parametric Stability

Counterexamples and sharpness constructions for sequential stability of the value function and
solution mapping of parametric optimization problems under variational convergence of the
objective function and feasible mapping, together with sharpness witnesses for the extended-real
variant of Berge's maximum theorem.

## Main declarations

- `Papers.arxiv_2608_25789.example_3_1`: lower hypo-limit value-function inequality without
  joint upper semicontinuity of the limit objective.
- `Papers.arxiv_2608_25789.example_3_2`: failure of lower hypo- and epi-limit value-function
  inequalities when inner feasible-mapping convergence fails.
- `Papers.arxiv_2608_25789.remark_MT0_1`, `Papers.arxiv_2608_25789.remark_MT0_2`,
  `Papers.arxiv_2608_25789.remark_MT0_3`, `Papers.arxiv_2608_25789.remark_MT0_4`,
  `Papers.arxiv_2608_25789.remark_MT0_5`, `Papers.arxiv_2608_25789.remark_MT0_no_cLiminf`:
  necessity of eventual local boundedness and continuous convergence, strictness of outer
  solution-mapping inclusions (including for concave objectives), and failure of inner continuous
  convergence of solution mappings.
- `Papers.arxiv_2608_25789.remark_cor_berge_tan`,
  `Papers.arxiv_2608_25789.remark_cor_berge_not_isc`,
  `Papers.arxiv_2608_25789.remark_cor_berge_solMap_not_isc`: extended-real continuous objective
  witness, necessity of inner semicontinuity of the feasible mapping for lower semicontinuity of
  the value function, and failure of inner semicontinuity (and continuity) of the solution mapping
  under continuous data.
- `Papers.arxiv_2608_25789.remark_MT1_tent`: tent-multifunction witness contrasting graphical
  convergence with pointwise Painlevé–Kuratowski convergence of feasible mappings.

## Source correspondence

- `ArXiv.tex`, Section 3 (`\label{sec:3}`, lines 641–1105):
  - Example 3.1 (lines 641–647, on Proposition 3.1(a)): `example_3_1`.
  - Example 3.2 (lines 651–655, on Proposition 3.1): `example_3_2`.
  - Remark 3.1 (`\label{ex:1}`, lines 693–813, on Theorem 3.1):
    `remark_MT0_1` (item 1, lines 696–715), `remark_MT0_2` (item 2, lines 717–729; also cited in
    Remark 3.4(1), lines 910–911), `remark_MT0_3` (item 3, lines 731–745), `remark_MT0_4` (item 4,
    first construction, lines 747–773), `remark_MT0_5` (item 4, concave construction, lines
    775–811).
  - Remark 3.2 (lines 815–840, on Theorem 3.1): `remark_MT0_no_cLiminf`.
  - Remark 3.3 (lines 855–866, on Corollary 3.1):
    `remark_cor_berge_tan` (item 2, line 862), `remark_cor_berge_solMap_not_isc` (item 3, line
    864), and companion value-function witness `remark_cor_berge_not_isc` (necessity of inner
    semicontinuity of `Φ` in Corollary 3.1(a) / Proposition 2.2(a)).
  - Remark 3.4 (`\label{ex:2}`, lines 907–1105, on Theorem 3.2): `remark_MT1_tent`
    (item 2, lines 913–1093; item 1 on lines 910–911 refers back to `remark_MT0_2`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set TopologicalSpace Topology

namespace Papers.arxiv_2608_25789

/-! ### Sharpness of Value Function Lower Limit Inequalities -/

/-- For $\Phi(y) \equiv [0, 1]$, $u^k(x, y) = y / (k + 1)$, and $u(x, y) = 0$ when $y > 0$ and
$-1$ when $y \le 0$, one has $u \le e\text{-}\liminf_k u^k$, partial upper semicontinuity of
$u(\cdot, y)$ for every $y$, $\Phi \subseteq g\text{-}\liminf_k \Phi$, and compact-valuedness of
$\Phi$, hence $v \le h\text{-}\liminf_k v^k$, whereas $u$ is not jointly upper semicontinuous on
$\mathbb{R} \times \mathbb{R}$. -/
theorem example_3_1 :
    let Φ : ℝ → Set ℝ := fun _ ↦ Set.Icc 0 1
    let uk : ℕ → ℝ → ℝ → EReal := fun k _ y ↦ ((y / ((k : ℝ) + 1) : ℝ) : EReal)
    let u : ℝ → ℝ → EReal := fun _ y ↦ if 0 < y then 0 else -1
    ((fun p : ℝ × ℝ ↦ u p.1 p.2) ≤ eLiminf (fun k p ↦ uk k p.1 p.2)) ∧
    (∀ y : ℝ, UpperSemicontinuous (fun x ↦ u x y)) ∧
    (∀ y : ℝ, Φ y ⊆ gLiminf (fun _ ↦ Φ) y) ∧
    IsCompactValued Φ ∧
    ¬ UpperSemicontinuous (fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
    (valueFn u Φ ≤ hLiminf (fun k ↦ valueFn (uk k) Φ)) := by
  intro Φ uk u
  have he : (fun p : ℝ × ℝ ↦ u p.1 p.2) ≤ eLiminf (fun k p ↦ uk k p.1 p.2) := by
    rw [le_eLiminf_iff]
    rintro ⟨x, y⟩ pk hpk
    have hy_t : Tendsto (fun k ↦ (pk k).2) atTop (𝓝 y) :=
      continuous_snd.continuousAt.tendsto.comp hpk
    have hk_t : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hdiv : Tendsto (fun k ↦ (pk k).2 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      hy_t.div_atTop hk_t
    have hlim : Tendsto (fun k ↦ uk k (pk k).1 (pk k).2) atTop (𝓝 (0 : EReal)) :=
      EReal.tendsto_coe.mpr hdiv
    rw [hlim.liminf_eq]
    dsimp [u]
    split_ifs <;> norm_num
  have husc_y : ∀ y : ℝ, UpperSemicontinuous (fun x ↦ u x y) := fun y ↦
    upperSemicontinuous_const
  have hΦ_g : ∀ y : ℝ, Φ y ⊆ gLiminf (fun _ ↦ Φ) y := fun y x hx ↦
    mem_gLiminf_iff_exists_seq.mpr ⟨fun _ ↦ y, fun _ ↦ x, tendsto_const_nhds,
      tendsto_const_nhds, Eventually.of_forall fun _ ↦ hx⟩
  have hcomp : IsCompactValued Φ := fun _ ↦ isCompact_Icc
  have hnot_usc : ¬ UpperSemicontinuous (fun p : ℝ × ℝ ↦ u p.1 p.2) := by
    intro husc
    have hle := husc.limsup_le (0, 0)
    have ht : Tendsto (fun k : ℕ ↦ ((0 : ℝ), 1 / ((k : ℝ) + 1))) atTop (𝓝 (0, 0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    have hcomp_le := (ht.limsup_comp_le_limsup (u := fun p : ℝ × ℝ ↦ u p.1 p.2)).trans hle
    have hval : ((fun p : ℝ × ℝ ↦ u p.1 p.2) ∘ fun k : ℕ ↦ ((0 : ℝ), 1 / ((k : ℝ) + 1))) =
        fun _ ↦ (0 : EReal) := funext fun k ↦ by
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      dsimp [u]
      exact ite_eq_left_iff.mpr (fun h ↦ absurd hk h)
    rw [hval, limsup_const] at hcomp_le
    have hu00 : u (0, 0).1 (0, 0).2 = (-1 : EReal) := by
      dsimp [u]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _))
    rw [hu00] at hcomp_le
    exact absurd (EReal.coe_le_coe_iff.mp hcomp_le) (by norm_num)
  exact ⟨he, husc_y, hΦ_g, hcomp, hnot_usc, prop_main0_a he hΦ_g hcomp husc_y⟩

/-- For $\Phi^k(y) \equiv [0, 1]$, $\Phi(y) \equiv [0, 2]$, and $u(x, y) = x$, the inner-limit
inclusions $\Phi \subseteq g\text{-}\liminf_k \Phi^k$ and
$\Phi \subseteq c\text{-}\liminf_k \Phi^k$ fail, and both lower value-function inequalities
$v \le h\text{-}\liminf_k v^k$ and $v \le e\text{-}\liminf_k v^k$ fail ($v^k \equiv 1$ while
$v \equiv 2$). -/
theorem example_3_2 :
    let Φk : ℕ → ℝ → Set ℝ := fun _ _ ↦ Set.Icc 0 1
    let Φ : ℝ → Set ℝ := fun _ ↦ Set.Icc 0 2
    let u : ℝ → ℝ → EReal := fun x _ ↦ (x : EReal)
    ¬ (∀ y : ℝ, Φ y ⊆ gLiminf Φk y) ∧
    ¬ (∀ y : ℝ, Φ y ⊆ cLiminf Φk y) ∧
    ¬ (valueFn u Φ ≤ hLiminf (fun k ↦ valueFn u (Φk k))) ∧
    ¬ (valueFn u Φ ≤ eLiminf (fun k ↦ valueFn u (Φk k))) := by
  intro Φk Φ u
  have hv_k : ∀ k y, valueFn u (Φk k) y = (1 : EReal) := fun k y ↦ by
    refine le_antisymm (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr hx.2) ?_
    exact le_valueFn (u := u) (Φ := Φk k) (y := y) (x := 1) ⟨zero_le_one, le_rfl⟩
  have hv : ∀ y, valueFn u Φ y = (2 : EReal) := fun y ↦ by
    refine le_antisymm (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr hx.2) ?_
    exact le_valueFn (u := u) (Φ := Φ) (y := y) (x := 2) ⟨by norm_num, le_rfl⟩
  have hnot_g : ¬ (∀ y : ℝ, Φ y ⊆ gLiminf Φk y) := by
    intro h
    obtain ⟨yk, xk, _, hxk, hev⟩ := mem_gLiminf_iff_exists_seq.mp
      (h 0 (show (2 : ℝ) ∈ Φ 0 from ⟨by norm_num, le_rfl⟩))
    have hle1 : ∀ᶠ k in atTop, xk k ≤ 1 := hev.mono fun k hk ↦ hk.2
    have hlim : (2 : ℝ) ≤ 1 := le_of_tendsto hxk hle1
    norm_num at hlim
  have hnot_c : ¬ (∀ y : ℝ, Φ y ⊆ cLiminf Φk y) := fun h ↦
    hnot_g fun y x hx ↦ cLiminf_subset_gLiminf Φk y (h y hx)
  have hnot_h : ¬ (valueFn u Φ ≤ hLiminf (fun k ↦ valueFn u (Φk k))) := by
    intro h
    obtain ⟨yk, _, hlim⟩ := le_hLiminf_iff.mp h 0
    have hfun : (fun k ↦ valueFn u (Φk k) (yk k)) = fun _ ↦ (1 : EReal) := funext fun k ↦ hv_k k _
    rw [hfun, liminf_const, hv 0] at hlim
    norm_num at hlim
  have hnot_e : ¬ (valueFn u Φ ≤ eLiminf (fun k ↦ valueFn u (Φk k))) := fun h ↦
    hnot_h (le_hLiminf_of_le_eLiminf h)
  exact ⟨hnot_g, hnot_c, hnot_h, hnot_e⟩

/-! ### Sharpness of Stability Under Continuous Convergence -/

/-- Necessity of eventual local boundedness for continuous value-function convergence and
solution-mapping nonemptiness: for $u^k(x, y) = |x| / (k + 1)$, $u(x, y) \equiv 0$, and
$\Phi(y) \equiv \mathbb{R}$, one has $u^k \xrightarrow{c} u$ and $\Phi \xrightarrow{c} \Phi$, yet
the stationary sequence $\{\Phi\}$ is not eventually locally bounded, $v^k \equiv +\infty$,
$v \equiv 0$, $S^k(y) \equiv \emptyset$, $S(y) \equiv \mathbb{R}$, and
$S \not\subseteq c\text{-}\liminf_k S^k$. -/
theorem remark_MT0_1 :
    let uk : ℕ → ℝ → ℝ → EReal := fun k x _ ↦ ((|x| / ((k : ℝ) + 1) : ℝ) : EReal)
    let u : ℝ → ℝ → EReal := fun _ _ ↦ 0
    let Φ : ℝ → Set ℝ := fun _ ↦ Set.univ
    TendstoCont (fun k (p : ℝ × ℝ) ↦ uk k p.1 p.2) (fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
    TendstoContMap (fun _ ↦ Φ) Φ ∧
    ¬ IsElb (fun _ : ℕ ↦ Φ) ∧
    (∀ k y, valueFn (uk k) Φ y = ⊤) ∧
    (∀ y, valueFn u Φ y = 0) ∧
    (∀ k y, solMap (uk k) Φ y = ∅) ∧
    (∀ y, solMap u Φ y = Set.univ) ∧
    ¬ (∀ y, solMap u Φ y ⊆ cLiminf (fun k ↦ solMap (uk k) Φ) y) := by
  intro uk u Φ
  have hu : TendstoCont (fun k (p : ℝ × ℝ) ↦ uk k p.1 p.2) (fun p : ℝ × ℝ ↦ u p.1 p.2) := by
    rintro ⟨x, y⟩ pk hpk
    have hx_t : Tendsto (fun k ↦ |(pk k).1|) atTop (𝓝 |x|) :=
      (continuous_abs.comp continuous_fst).continuousAt.tendsto.comp hpk
    have hk_t : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact EReal.tendsto_coe.mpr (hx_t.div_atTop hk_t)
  have hΦ : TendstoContMap (fun _ ↦ Φ) Φ := fun y yk _ ↦ by
    refine ⟨?_, ?_⟩
    · ext z; simp [Φ, TopologicalSpace.seqSetLimsup_const]
    · ext z; simp [Φ, TopologicalSpace.seqSetLiminf_const]
  have hnot_elb : ¬ IsElb (fun _ : ℕ ↦ Φ) := by
    intro helb
    obtain ⟨N, hB⟩ := helb 0 (fun _ ↦ 0) tendsto_const_nhds
    obtain ⟨r, hr⟩ := hB.subset_closedBall (0 : ℝ)
    have hmem : r + 1 ∈ ⋃ k ≥ N, Φ k := mem_iUnion₂.mpr ⟨N, le_rfl, mem_univ _⟩
    have hball := Metric.mem_closedBall.mp (hr hmem)
    rw [Real.dist_eq, sub_zero] at hball
    linarith [le_abs_self (r + 1)]
  have hvk : ∀ k y, valueFn (uk k) Φ y = ⊤ := fun k y ↦ by
    rw [eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun (a : EReal) ha ↦ ?_
    induction a with
    | bot => exact bot_le
    | top => exact False.elim (lt_irrefl (⊤ : EReal) ha)
    | coe r =>
      let x : ℝ := max r 0 * ((k : ℝ) + 1) + ((k : ℝ) + 1)
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hval : (r : EReal) ≤ uk k x y := by
        refine EReal.coe_le_coe_iff.mpr ?_
        have hpos : 0 ≤ x := by positivity
        rw [abs_of_nonneg hpos]
        dsimp [x]
        rw [add_div, mul_div_cancel_right₀ _ hkpos.ne', div_self hkpos.ne']
        linarith [le_max_left r 0]
      exact hval.trans (le_valueFn (u := uk k) (Φ := Φ) (mem_univ x))
  have hv : ∀ y, valueFn u Φ y = 0 := fun y ↦
    le_antisymm (iSup₂_le fun _ _ ↦ le_rfl) (le_valueFn (u := u) (Φ := Φ) (mem_univ (0 : ℝ)))
  have hSk : ∀ k y, solMap (uk k) Φ y = ∅ := fun k y ↦ by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    have heq := hx.2
    rw [hvk k y] at heq
    exact EReal.coe_ne_top _ heq
  have hS : ∀ y, solMap u Φ y = Set.univ := fun y ↦ by
    ext x; simp [mem_solMap_iff, u, hv y, Φ]
  have hnot_c : ¬ (∀ y, solMap u Φ y ⊆ cLiminf (fun k ↦ solMap (uk k) Φ) y) := by
    intro h
    have hmem : (0 : ℝ) ∈ cLiminf (fun k ↦ solMap (uk k) Φ) 0 :=
      h 0 (by rw [hS 0]; exact mem_univ _)
    obtain ⟨xk, _, hev⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp
      (hmem (fun _ ↦ 0) tendsto_const_nhds)
    obtain ⟨k, hk⟩ := hev.exists
    change xk k ∈ solMap (uk k) Φ 0 at hk
    rw [hSk k 0] at hk
    exact hk
  exact ⟨hu, hΦ, hnot_elb, hvk, hv, hSk, hS, hnot_c⟩

/-- Continuous convergence of the objective functions cannot be weakened to uniform or pointwise
convergence for outer graphical stability of the solution mappings: for the stationary objective
$u(x, y) = \mathbf{1}_{\mathbb{Q}}(x)$ and $\Phi(y) \equiv [0, 1]$, one has
$\Phi \xrightarrow{c} \Phi$, $u \not\xrightarrow{c} u$, $v(y) \equiv 1$, and
$S(y) = [0, 1] \cap \mathbb{Q}$, while $g\text{-}\limsup_k S(y) \not\subseteq S(y)$. -/
theorem remark_MT0_2 :
    let u : ℝ → ℝ → EReal := fun x _ ↦ by
      classical exact if x ∈ Set.range ((↑) : ℚ → ℝ) then 1 else 0
    let Φ : ℝ → Set ℝ := fun _ ↦ Set.Icc 0 1
    TendstoContMap (fun _ ↦ Φ) Φ ∧
    ¬ TendstoCont (fun _ (p : ℝ × ℝ) ↦ u p.1 p.2) (fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
    (∀ y, valueFn u Φ y = 1) ∧
    (∀ y, solMap u Φ y = Set.Icc 0 1 ∩ Set.range ((↑) : ℚ → ℝ)) ∧
    ¬ (∀ y, gLimsup (fun _ ↦ solMap u Φ) y ⊆ solMap u Φ y) := by
  intro u Φ
  have hΦ : TendstoContMap (fun _ ↦ Φ) Φ := fun y yk _ ↦ by
    refine ⟨?_, ?_⟩
    · ext z; simp [Φ, TopologicalSpace.seqSetLimsup_const, isClosed_Icc.closure_eq]
    · ext z; simp [Φ, TopologicalSpace.seqSetLiminf_const, isClosed_Icc.closure_eq]
  have hnot_c : ¬ TendstoCont (fun _ (p : ℝ × ℝ) ↦ u p.1 p.2) (fun p : ℝ × ℝ ↦ u p.1 p.2) := by
    intro hcont
    have ht : Tendsto (fun k : ℕ ↦ (Real.sqrt 2 / ((k : ℝ) + 1), (0 : ℝ))) atTop (𝓝 (0, 0)) :=
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).prodMk_nhds tendsto_const_nhds
    have hlim := hcont (0, 0) _ ht
    have h0_val : (fun p : ℝ × ℝ ↦ u p.1 p.2) (0, 0) = 1 := by
      have h0 : (0 : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := ⟨0, by norm_num⟩
      simp [u, h0]
    have hneq_rat : ∀ k : ℕ, Real.sqrt 2 / ((k : ℝ) + 1) ∉ Set.range ((↑) : ℚ → ℝ) := by
      rintro k ⟨q, hq⟩
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hsq : Real.sqrt 2 = ((q : ℝ) * ((k : ℝ) + 1)) := by
        rw [hq]; field_simp
      exact irrational_sqrt_two ⟨q * ((k + 1 : ℕ) : ℚ), by push_cast; exact hsq.symm⟩
    have hval_k : (fun k : ℕ ↦ u (Real.sqrt 2 / ((k : ℝ) + 1)) 0) = fun _ ↦ (0 : EReal) :=
      funext fun k ↦ by simp [u, hneq_rat k]
    change Tendsto (fun k : ℕ ↦ u (Real.sqrt 2 / ((k : ℝ) + 1)) 0) atTop
      (𝓝 ((fun p : ℝ × ℝ ↦ u p.1 p.2) (0, 0))) at hlim
    rw [hval_k, h0_val] at hlim
    have heq01 : (0 : EReal) = 1 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at heq01
  have hv : ∀ y, valueFn u Φ y = 1 := fun y ↦ by
    refine le_antisymm (iSup₂_le fun x _ ↦ ?_) ?_
    · dsimp [u]; split_ifs <;> norm_num
    · have h0 : (0 : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := ⟨0, by norm_num⟩
      have h01 : u 0 y = 1 := by simp [u, h0]
      rw [← h01]
      exact le_valueFn (u := u) (Φ := Φ) (show (0 : ℝ) ∈ Φ y from ⟨le_rfl, zero_le_one⟩)
  have hS : ∀ y, solMap u Φ y = Set.Icc 0 1 ∩ Set.range ((↑) : ℚ → ℝ) := fun y ↦ by
    ext x
    simp only [mem_solMap_iff, mem_inter_iff, hv y, Φ, u]
    constructor
    · rintro ⟨hx, hval⟩
      refine ⟨hx, ?_⟩
      by_contra hnr
      simp only [hnr, ↓reduceIte] at hval
      norm_num at hval
    · rintro ⟨hx, hr⟩
      exact ⟨hx, by simp [hr]⟩
  have hnot_sup : ¬ (∀ y, gLimsup (fun _ ↦ solMap u Φ) y ⊆ solMap u Φ y) := by
    intro hsup
    have hirr : Real.sqrt 2 / 2 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> [positivity; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]]
    have hmem_g : Real.sqrt 2 / 2 ∈ gLimsup (fun _ ↦ solMap u Φ) 0 := by
      have hseq : ∀ k : ℕ, ∃ q : ℚ,
          (q : ℝ) ∈ Set.Ioo (max 0 (Real.sqrt 2 / 2 - 1 / ((k : ℝ) + 1))) (Real.sqrt 2 / 2) :=
        fun k ↦ exists_rat_btwn (max_lt
          (by linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)])
          (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]))
      choose qk hqk using hseq
      have hqk_t : Tendsto (fun k : ℕ ↦ (qk k : ℝ)) atTop (𝓝 (Real.sqrt 2 / 2)) := by
        have hlo : Tendsto (fun k : ℕ ↦ Real.sqrt 2 / 2 - 1 / ((k : ℝ) + 1)) atTop
            (𝓝 (Real.sqrt 2 / 2)) := by
          have : Tendsto (fun k : ℕ ↦ Real.sqrt 2 / 2 - 1 / ((k : ℝ) + 1)) atTop
              (𝓝 (Real.sqrt 2 / 2 - 0)) :=
            tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using this
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
          (fun k ↦ ((le_max_right (0 : ℝ) (Real.sqrt 2 / 2 - 1 / ((k : ℝ) + 1))).trans_lt
            (hqk k).1).le)
          (fun k ↦ (hqk k).2.le)
      have hqk_S : ∀ k : ℕ, (qk k : ℝ) ∈ solMap u Φ 0 := fun k ↦ by
        rw [hS 0]
        exact ⟨⟨(le_max_left _ _).trans (hqk k).1.le, (hqk k).2.le.trans hirr.2⟩, ⟨qk k, rfl⟩⟩
      exact mem_gLimsup_iff_exists_subseq.mpr
        ⟨id, fun _ ↦ 0, fun k ↦ (qk k : ℝ), strictMono_id, tendsto_const_nhds, hqk_t, hqk_S⟩
    have hmem_S := hsup 0 hmem_g
    rw [hS 0] at hmem_S
    obtain ⟨q, hq⟩ := hmem_S.2
    exact irrational_sqrt_two ⟨2 * q, by push_cast; linarith⟩
  exact ⟨hΦ, hnot_c, hv, hS, hnot_sup⟩

/-- Continuous convergence of the feasible mappings cannot be weakened to uniform or pointwise
convergence for outer graphical stability of the solution mappings: for $u(x, y) \equiv 1$ and
the stationary mapping $\Phi(y) = \{0\}$ when $y \in \mathbb{Q}$ and $\{1\}$ when
$y \notin \mathbb{Q}$, one has $u \xrightarrow{c} u$, $\Phi \not\xrightarrow{c} \Phi$, and
$S(y) = \Phi(y)$, while $g\text{-}\limsup_k S(y) \not\subseteq S(y)$. -/
theorem remark_MT0_3 :
    let u : ℝ → ℝ → EReal := fun _ _ ↦ 1
    let Φ : ℝ → Set ℝ := fun y ↦ by
      classical exact if y ∈ Set.range ((↑) : ℚ → ℝ) then {0} else {1}
    TendstoCont (fun _ (p : ℝ × ℝ) ↦ u p.1 p.2) (fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
    ¬ TendstoContMap (fun _ ↦ Φ) Φ ∧
    (∀ y, solMap u Φ y = Φ y) ∧
    ¬ (∀ y, gLimsup (fun _ ↦ solMap u Φ) y ⊆ solMap u Φ y) := by
  intro u Φ
  have hu : TendstoCont (fun _ (p : ℝ × ℝ) ↦ u p.1 p.2) (fun p : ℝ × ℝ ↦ u p.1 p.2) :=
    fun _ _ _ ↦ tendsto_const_nhds
  have hS : ∀ y, solMap u Φ y = Φ y := fun y ↦ by
    ext x
    simp only [mem_solMap_iff, and_iff_left_iff_imp]
    intro hx
    have hval : valueFn u Φ y = (1 : EReal) :=
      le_antisymm (iSup₂_le fun _ _ ↦ le_rfl) (le_valueFn (u := u) (Φ := Φ) hx)
    rw [hval]
  have hnot_sup : ¬ (∀ y, gLimsup (fun _ ↦ solMap u Φ) y ⊆ solMap u Φ y) := by
    intro hsup
    have hmem_g : (1 : ℝ) ∈ gLimsup (fun _ ↦ solMap u Φ) 0 := by
      have hseq_irr : ∀ k : ℕ, Real.sqrt 2 / ((k : ℝ) + 1) ∉ Set.range ((↑) : ℚ → ℝ) := by
        rintro k ⟨q, hq⟩
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        exact irrational_sqrt_two ⟨q * ((k + 1 : ℕ) : ℚ), by
          push_cast; rw [hq]; field_simp⟩
      have hmem : ∀ k : ℕ, (1 : ℝ) ∈ solMap u Φ (Real.sqrt 2 / ((k : ℝ) + 1)) := fun k ↦ by
        rw [hS]; simp [Φ, hseq_irr k]
      have ht : Tendsto (fun k : ℕ ↦ Real.sqrt 2 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact mem_gLimsup_iff_exists_subseq.mpr
        ⟨id, fun k ↦ Real.sqrt 2 / ((k : ℝ) + 1), fun _ ↦ 1, strictMono_id, ht,
          tendsto_const_nhds, hmem⟩
    have hmem_S := hsup 0 hmem_g
    rw [hS 0] at hmem_S
    have h0 : (0 : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := ⟨0, by norm_num⟩
    simp only [Φ, h0, ↓reduceIte, mem_singleton_iff] at hmem_S
    norm_num at hmem_S
  have hnot_c : ¬ TendstoContMap (fun _ ↦ Φ) Φ := fun hcont ↦
    hnot_sup fun y x hx ↦ by
      have hsub := (tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset.mp hcont).2 y
      rw [hS y]
      have heq : (fun _ : ℕ ↦ solMap u Φ) = fun _ ↦ Φ := funext fun _ ↦ funext hS
      rw [heq] at hx
      exact hsub hx
  exact ⟨hu, hnot_c, hS, hnot_sup⟩

/-- Strictness of the outer graphical limit inclusion for solution mappings under continuous
convergence: for the piecewise-linear function $f(x) = x$ ($x < 1$), $2 - x$ ($1 \le x < 2$),
$x - 2$ ($2 \le x$), objective $u(x, y) = f(x)$, $\Phi^k(y) = [0, 3 + 1 / (k + 1)]$, and
$\Phi(y) = [0, 3]$, one has $u \xrightarrow{c} u$, $\Phi^k \xrightarrow{c} \Phi$,
$S^k(y) = \{3 + 1 / (k + 1)\}$, $S(y) = \{1, 3\}$, and strict inclusion
$\limsup_k S^k(y^k) \subsetneq S(y)$ along every sequence $y^k \to y$. -/
theorem remark_MT0_4 :
    let f : ℝ → ℝ := fun x ↦ if x < 1 then x else if x < 2 then 2 - x else x - 2
    let u : ℝ → ℝ → EReal := fun x _ ↦ (f x : EReal)
    let Φk : ℕ → ℝ → Set ℝ := fun k _ ↦ Set.Icc 0 (3 + 1 / ((k : ℝ) + 1))
    let Φ : ℝ → Set ℝ := fun _ ↦ Set.Icc 0 3
    TendstoCont (fun _ (p : ℝ × ℝ) ↦ u p.1 p.2) (fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
    TendstoContMap Φk Φ ∧
    (∀ k y, solMap u (Φk k) y = {3 + 1 / ((k : ℝ) + 1)}) ∧
    (∀ y, solMap u Φ y = {1, 3}) ∧
    (∀ y : ℝ, ∀ yk : ℕ → ℝ, Tendsto yk atTop (𝓝 y) →
      TopologicalSpace.seqSetLimsup (fun k ↦ solMap u (Φk k) (yk k)) ⊂ solMap u Φ y) := by
  intro f u Φk Φ
  have hf_cont : Continuous f := by
    have heq2 : f = fun x ↦ 1 - |x - 1| + max (x - 2) 0 * 2 := by
      ext x; dsimp [f]
      split_ifs with h1 h2
      · rw [abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
    rw [heq2]
    exact (continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const))).add
      (((continuous_id.sub continuous_const).max continuous_const).mul continuous_const)
  have hu : TendstoCont (fun _ (p : ℝ × ℝ) ↦ u p.1 p.2) (fun p : ℝ × ℝ ↦ u p.1 p.2) := by
    rintro ⟨x, y⟩ pk hpk
    exact EReal.tendsto_coe.mpr
      (hf_cont.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hpk))
  have hΦ : TendstoContMap Φk Φ := fun y yk _ ↦ by
    rw [tendstoPK_iff_subset]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨φ, xj, hφ, hxj, hmem⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hx
      have h0 : (0 : ℝ) ≤ x :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hxj
          (Eventually.of_forall fun j ↦ (hmem j).1)
      have h3 : x ≤ 3 := by
        have ht : Tendsto (fun j : ℕ ↦ 3 + 1 / ((φ j : ℝ) + 1)) atTop (𝓝 3) := by
          have h1 : Tendsto (fun j : ℕ ↦ (3 : ℝ) + 1 / ((φ j : ℝ) + 1)) atTop (𝓝 (3 + 0)) :=
            tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
          simpa using h1
        exact le_of_tendsto_of_tendsto hxj ht (Eventually.of_forall fun j ↦ (hmem j).2)
      exact ⟨h0, h3⟩
    · exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
        ⟨fun _ ↦ x, tendsto_const_nhds, Eventually.of_forall fun k ↦
          ⟨hx.1, hx.2.trans (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])⟩⟩
  have hvk : ∀ k y, valueFn u (Φk k) y = ((1 + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := fun k y ↦ by
    have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hbd : ∀ x ∈ Φk k y, f x ≤ 1 + 1 / ((k : ℝ) + 1) := fun x hx ↦ by
      dsimp [f]
      split_ifs with h1 h2 <;> linarith [hx.1, hx.2]
    refine le_antisymm (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (hbd x hx)) ?_
    have hmem : 3 + 1 / ((k : ℝ) + 1) ∈ Φk k y := ⟨by linarith, le_rfl⟩
    have hval : f (3 + 1 / ((k : ℝ) + 1)) = 1 + 1 / ((k : ℝ) + 1) := by
      dsimp [f]
      rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_right_iff.mpr (fun h ↦ by linarith)]
      ring
    have heq_u : ((1 + 1 / ((k : ℝ) + 1) : ℝ) : EReal) = u (3 + 1 / ((k : ℝ) + 1)) y := by
      dsimp [u]; rw [hval]; push_cast; rfl
    rw [heq_u]
    exact le_valueFn (u := u) (Φ := Φk k) hmem
  have hSk : ∀ k y, solMap u (Φk k) y = {3 + 1 / ((k : ℝ) + 1)} := fun k y ↦ by
    ext x
    simp only [mem_solMap_iff, hvk k y, mem_singleton_iff, u, EReal.coe_eq_coe_iff]
    have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    constructor
    · rintro ⟨hx, hfx⟩
      dsimp [f] at hfx
      split_ifs at hfx <;> linarith [hx.1, hx.2]
    · rintro rfl
      refine ⟨⟨by linarith, le_rfl⟩, ?_⟩
      dsimp [f]
      rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_right_iff.mpr (fun h ↦ by linarith)]
      ring
  have hv : ∀ y, valueFn u Φ y = (1 : EReal) := fun y ↦ by
    refine le_antisymm (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
    · dsimp [f]; split_ifs <;> linarith [hx.1, hx.2]
    · have h1 : f 1 = 1 := by
        dsimp [f]
        rw [ite_eq_right_iff.mpr (fun h ↦ by linarith),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num) h)]
        norm_num
      calc (1 : EReal) = u 1 y := by dsimp [u]; rw [h1]; rfl
        _ ≤ valueFn u Φ y := le_valueFn (u := u) (Φ := Φ) ⟨zero_le_one, by norm_num⟩
  have hS : ∀ y, solMap u Φ y = {1, 3} := fun y ↦ by
    ext x
    simp only [mem_solMap_iff, hv y, mem_insert_iff, mem_singleton_iff, u]
    norm_cast
    constructor
    · rintro ⟨hx, hfx⟩
      dsimp [f] at hfx
      split_ifs at hfx with h1 h2
      · linarith
      · left; linarith
      · right; linarith
    · rintro (rfl | rfl)
      · refine ⟨⟨zero_le_one, by norm_num⟩, ?_⟩
        dsimp [f]
        rw [ite_eq_right_iff.mpr (fun h ↦ by linarith),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num) h)]
        norm_num
      · refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
        dsimp [f]
        rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_right_iff.mpr (fun h ↦ by linarith)]
        norm_num
  refine ⟨hu, hΦ, hSk, hS, fun y yk _ ↦ ?_⟩
  have hlim_S : TopologicalSpace.seqSetLimsup (fun k ↦ solMap u (Φk k) (yk k)) = {3} := by
    ext x
    rw [TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq]
    constructor
    · rintro ⟨φ, xj, hφ, hxj, hmem⟩
      have heq : xj = fun j ↦ 3 + 1 / ((φ j : ℝ) + 1) := funext fun j ↦ by
        have := hmem j; rw [hSk] at this; exact this
      have ht : Tendsto (fun j : ℕ ↦ 3 + 1 / ((φ j : ℝ) + 1)) atTop (𝓝 3) := by
        have h1 : Tendsto (fun j : ℕ ↦ (3 : ℝ) + 1 / ((φ j : ℝ) + 1)) atTop (𝓝 (3 + 0)) :=
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
        simpa using h1
      rw [heq] at hxj
      exact tendsto_nhds_unique hxj ht
    · rintro rfl
      refine ⟨id, fun k ↦ 3 + 1 / ((k : ℝ) + 1), strictMono_id, ?_, fun k ↦ ?_⟩
      · have h1 : Tendsto (fun k : ℕ ↦ (3 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (3 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using h1
      · rw [hSk]; rfl
  rw [hlim_S, hS y]
  refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [mem_singleton_iff] at hx; subst hx; simp
  · have h13 : (1 : ℝ) ∈ ({3} : Set ℝ) := hsub (by simp)
    norm_num at h13

/-- Strictness of the outer limit inclusion for solution mappings even under concavity of the
objectives: for the concave function $f(x) = x$ ($x < 1$), $1$ ($1 \le x < 2$), $3 - x$
($2 \le x$), $u^k(x, y) = f(x) / (k + 1)$, $u(x, y) \equiv 0$, and $\Phi(y) \equiv [0, 3]$, one
has $u^k \xrightarrow{c} u$, $\Phi \xrightarrow{c} \Phi$, $S^k(y) = [1, 2]$, $S(y) = [0, 3]$, and
$\limsup_k S^k(y^k) \subsetneq S(y)$ along every sequence $y^k \to y$. -/
theorem remark_MT0_5 :
    let f : ℝ → ℝ := fun x ↦ if x < 1 then x else if x < 2 then 1 else 3 - x
    let uk : ℕ → ℝ → ℝ → EReal := fun k x _ ↦ ((f x / ((k : ℝ) + 1) : ℝ) : EReal)
    let u : ℝ → ℝ → EReal := fun _ _ ↦ 0
    let Φ : ℝ → Set ℝ := fun _ ↦ Set.Icc 0 3
    TendstoCont (fun k (p : ℝ × ℝ) ↦ uk k p.1 p.2) (fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
    TendstoContMap (fun _ ↦ Φ) Φ ∧
    ConcaveOn ℝ Set.univ f ∧
    (∀ k y, solMap (uk k) Φ y = Set.Icc 1 2) ∧
    (∀ y, solMap u Φ y = Set.Icc 0 3) ∧
    (∀ y : ℝ, ∀ yk : ℕ → ℝ, Tendsto yk atTop (𝓝 y) →
      TopologicalSpace.seqSetLimsup (fun k ↦ solMap (uk k) Φ (yk k)) ⊂ solMap u Φ y) := by
  intro f uk u Φ
  have hf_min : f = fun x ↦ min 1 (min x (3 - x)) := by
    ext x; dsimp [f]
    split_ifs with h1 h2
    · have hm1 : min x (3 - x) = x := min_eq_left (by linarith)
      rw [hm1, min_eq_right h1.le]
    · rw [min_eq_left]; exact le_min (not_lt.mp h1) (by linarith)
    · have hm2 : min x (3 - x) = 3 - x := min_eq_right (by linarith)
      rw [hm2, min_eq_right (by linarith)]
  have hf_concave : ConcaveOn ℝ Set.univ f := by
    rw [hf_min]
    have h1 : ConcaveOn ℝ Set.univ (fun _ : ℝ ↦ (1 : ℝ)) := concaveOn_const 1 convex_univ
    have h2 : ConcaveOn ℝ Set.univ (fun x : ℝ ↦ x) :=
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ).concaveOn convex_univ
    have h3 : ConcaveOn ℝ Set.univ (fun x : ℝ ↦ 3 - x) := by
      have : (fun x : ℝ ↦ 3 - x) = (fun x : ℝ ↦ (-1 : ℝ) • x + 3) := by ext x; ring
      rw [this]
      exact (LinearMap.lsmul ℝ ℝ (-1 : ℝ)).concaveOn convex_univ |>.add
        (concaveOn_const 3 convex_univ)
    exact h1.inf (h2.inf h3)
  have hf_cont : Continuous f := by
    rw [hf_min]
    exact continuous_const.min (continuous_id.min (continuous_const.sub continuous_id))
  have hu : TendstoCont (fun k (p : ℝ × ℝ) ↦ uk k p.1 p.2) (fun p : ℝ × ℝ ↦ u p.1 p.2) := by
    rintro ⟨x, y⟩ pk hpk
    have hf_t : Tendsto (fun k ↦ f (pk k).1) atTop (𝓝 (f x)) :=
      hf_cont.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hpk)
    have hk_t : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact EReal.tendsto_coe.mpr (hf_t.div_atTop hk_t)
  have hΦ : TendstoContMap (fun _ ↦ Φ) Φ := fun y yk _ ↦ by
    refine ⟨?_, ?_⟩
    · ext z; simp [Φ, TopologicalSpace.seqSetLimsup_const, isClosed_Icc.closure_eq]
    · ext z; simp [Φ, TopologicalSpace.seqSetLiminf_const, isClosed_Icc.closure_eq]
  have hvk : ∀ k y, valueFn (uk k) Φ y = ((1 / ((k : ℝ) + 1) : ℝ) : EReal) := fun k y ↦ by
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine le_antisymm (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
    · rw [div_le_div_iff_of_pos_right hkpos, hf_min]
      exact min_le_left _ _
    · have h1 : f 1 = 1 := by
        dsimp [f]
        rw [ite_eq_right_iff.mpr (fun h ↦ by linarith),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num) h)]
      calc ((1 / ((k : ℝ) + 1) : ℝ) : EReal) = uk k 1 y := by dsimp [uk]; rw [h1]
        _ ≤ valueFn (uk k) Φ y := le_valueFn (u := uk k) (Φ := Φ)
            (show (1 : ℝ) ∈ Φ y from ⟨zero_le_one, by norm_num⟩)
  have hSk : ∀ k y, solMap (uk k) Φ y = Set.Icc 1 2 := fun k y ↦ by
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    ext x
    simp only [mem_solMap_iff, hvk k y, uk, EReal.coe_eq_coe_iff, div_left_inj₀ hkpos.ne']
    constructor
    · rintro ⟨_, hfx⟩
      dsimp [f] at hfx
      split_ifs at hfx with h1 h2
      · linarith
      · exact ⟨not_lt.mp h1, h2.le⟩
      · exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [hf_min]
      exact min_eq_left (le_min h1 (by linarith))
  have hv : ∀ y, valueFn u Φ y = 0 := fun y ↦
    le_antisymm (iSup₂_le fun _ _ ↦ le_rfl)
      (le_valueFn (u := u) (Φ := Φ) ⟨le_rfl, by norm_num⟩)
  have hS : ∀ y, solMap u Φ y = Set.Icc 0 3 := fun y ↦ by
    ext x; simp [mem_solMap_iff, u, hv y, Φ]
  refine ⟨hu, hΦ, hf_concave, hSk, hS, fun y yk _ ↦ ?_⟩
  have heq : (fun k ↦ solMap (uk k) Φ (yk k)) = fun _ ↦ Set.Icc 1 2 := funext fun k ↦ hSk k _
  rw [heq, TopologicalSpace.seqSetLimsup_const, isClosed_Icc.closure_eq, hS y]
  refine ⟨fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun hsub ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := hsub ⟨le_rfl, by norm_num⟩
  linarith [h0.1]

/-- Failure of inner continuous convergence $S \subseteq c\text{-}\liminf_k S^k$ for continuous
objectives and compact-valued feasible mappings under continuous convergence: for
$u^k(x, y) = |x| / (k + 1)$, $u(x, y) \equiv 0$, and $\Phi(y) \equiv [-1, 1]$, one has
$u^k \xrightarrow{c} u$, $\Phi \xrightarrow{c} \Phi$, $v^k \equiv 1 / (k + 1)$, $v \equiv 0$,
$S^k(y) \equiv \{-1, 1\}$, $S(y) \equiv [-1, 1]$, and $S(y) \not\subseteq \liminf_k S^k(y^k)$
along every sequence $y^k \to y$. -/
theorem remark_MT0_no_cLiminf :
    let uk : ℕ → ℝ → ℝ → EReal := fun k x _ ↦ ((|x| / ((k : ℝ) + 1) : ℝ) : EReal)
    let u : ℝ → ℝ → EReal := fun _ _ ↦ 0
    let Φ : ℝ → Set ℝ := fun _ ↦ Set.Icc (-1) 1
    TendstoCont (fun k (p : ℝ × ℝ) ↦ uk k p.1 p.2) (fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
    TendstoContMap (fun _ ↦ Φ) Φ ∧
    (∀ k y, valueFn (uk k) Φ y = ((1 / ((k : ℝ) + 1) : ℝ) : EReal)) ∧
    (∀ y, valueFn u Φ y = 0) ∧
    (∀ k y, solMap (uk k) Φ y = {-1, 1}) ∧
    (∀ y, solMap u Φ y = Set.Icc (-1) 1) ∧
    (∀ y : ℝ, ∀ yk : ℕ → ℝ, Tendsto yk atTop (𝓝 y) →
      ¬ (solMap u Φ y ⊆ TopologicalSpace.seqSetLiminf (fun k ↦ solMap (uk k) Φ (yk k)))) := by
  intro uk u Φ
  have hu : TendstoCont (fun k (p : ℝ × ℝ) ↦ uk k p.1 p.2) (fun p : ℝ × ℝ ↦ u p.1 p.2) := by
    rintro ⟨x, y⟩ pk hpk
    have hx_t : Tendsto (fun k ↦ |(pk k).1|) atTop (𝓝 |x|) :=
      (continuous_abs.comp continuous_fst).continuousAt.tendsto.comp hpk
    have hk_t : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact EReal.tendsto_coe.mpr (hx_t.div_atTop hk_t)
  have hΦ : TendstoContMap (fun _ ↦ Φ) Φ := fun y yk _ ↦ by
    refine ⟨?_, ?_⟩
    · ext z; simp [Φ, TopologicalSpace.seqSetLimsup_const, isClosed_Icc.closure_eq]
    · ext z; simp [Φ, TopologicalSpace.seqSetLiminf_const, isClosed_Icc.closure_eq]
  have hvk : ∀ k y, valueFn (uk k) Φ y = ((1 / ((k : ℝ) + 1) : ℝ) : EReal) := fun k y ↦ by
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine le_antisymm (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
    · rw [div_le_div_iff_of_pos_right hkpos, abs_le]; exact hx
    · have hval : uk k 1 y = ((1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
        simp [uk, abs_of_pos zero_lt_one]
      rw [← hval]
      exact le_valueFn (u := uk k) (Φ := Φ) (show (1 : ℝ) ∈ Φ y from ⟨by norm_num, le_rfl⟩)
  have hSk : ∀ k y, solMap (uk k) Φ y = {-1, 1} := fun k y ↦ by
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    ext x
    simp only [mem_solMap_iff, hvk k y, uk, EReal.coe_eq_coe_iff, div_left_inj₀ hkpos.ne',
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hx, habs⟩
      rcases abs_eq zero_le_one |>.mp habs with rfl | rfl <;> [right; left] <;> rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨le_rfl, by norm_num⟩, by norm_num⟩
      · exact ⟨⟨by norm_num, le_rfl⟩, by norm_num⟩
  have hv : ∀ y, valueFn u Φ y = 0 := fun y ↦
    le_antisymm (iSup₂_le fun _ _ ↦ le_rfl)
      (le_valueFn (u := u) (Φ := Φ) (show (0 : ℝ) ∈ Φ y from ⟨by norm_num, by norm_num⟩))
  have hS : ∀ y, solMap u Φ y = Set.Icc (-1) 1 := fun y ↦ by
    ext x; simp [mem_solMap_iff, u, hv y, Φ]
  refine ⟨hu, hΦ, hvk, hv, hSk, hS, fun y yk _ hsub ↦ ?_⟩
  have h0_mem : (0 : ℝ) ∈ solMap u Φ y := by rw [hS y]; exact ⟨by norm_num, by norm_num⟩
  have heq : (fun k ↦ solMap (uk k) Φ (yk k)) = fun _ ↦ ({-1, 1} : Set ℝ) :=
    funext fun k ↦ hSk k _
  have h0_lim : (0 : ℝ) ∈ TopologicalSpace.seqSetLiminf (fun _ : ℕ ↦ ({-1, 1} : Set ℝ)) := by
    rw [← heq]; exact hsub h0_mem
  have hcl : IsClosed ({-1, 1} : Set ℝ) := isClosed_singleton.union isClosed_singleton
  rw [TopologicalSpace.seqSetLiminf_const, hcl.closure_eq] at h0_lim
  rcases h0_lim with h | h <;> norm_num at h

/-! ### Extended-Real Berge Maximum Theorem Sharpness Witnesses -/

/-- Witness for the extended-real Berge maximum theorem with infinite objective values: for
$f(x) = -\infty$ when $x \le -\pi / 2$, $\tan x$ when $|x| < \pi / 2$, and $+\infty$ when
$x \ge \pi / 2$, with $u(x, y) = f(x)$ and $\Phi(y) = \{y\}$, the objective $f$ is continuous into
$\overline{\mathbb{R}}$, the stationary sequence $\{\Phi\}$ is continuously convergent and
eventually locally bounded, $v(y) = f(y)$, and $S(y) = \{y\}$. -/
theorem remark_cor_berge_tan :
    let f : ℝ → EReal := fun x ↦
      if x ≤ -(Real.pi / 2) then ⊥ else if x < Real.pi / 2 then (Real.tan x : EReal) else ⊤
    let u : ℝ → ℝ → EReal := fun x _ ↦ f x
    let Φ : ℝ → Set ℝ := fun y ↦ {y}
    Continuous f ∧
    TendstoContMap (fun _ ↦ Φ) Φ ∧
    IsElb (fun _ : ℕ ↦ Φ) ∧
    (∀ y : ℝ, valueFn u Φ y = f y) ∧
    (∀ y : ℝ, solMap u Φ y = {y}) := by
  intro f u Φ
  have hpi : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases lt_trichotomy x (-(Real.pi / 2)) with hx_lt | rfl | hx_gt
    · have hev : ∀ᶠ z in 𝓝 x, f z = ⊥ := by
        filter_upwards [isOpen_Iio.eventually_mem hx_lt] with z hz
        exact ite_eq_left_iff.mpr (fun h ↦ absurd (le_of_lt hz) h)
      exact continuousAt_const.congr (EventuallyEq.symm hev)
    · rw [ContinuousAt]
      have hf_neg_pi : f (-(Real.pi / 2)) = ⊥ :=
        ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)
      rw [hf_neg_pi, ← nhdsLE_sup_nhdsGT (-(Real.pi / 2))]
      refine Filter.Tendsto.sup ?_ ?_
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_mem_nhdsWithin] with z hz
        dsimp [f]
        exact (ite_eq_left_iff.mpr (fun h ↦ absurd hz h)).symm
      · have ht : Tendsto (fun z : ℝ ↦ (Real.tan z : EReal)) (𝓝[>] (-(Real.pi / 2))) (𝓝 ⊥) :=
          EReal.tendsto_coe_atBot.comp Real.tendsto_tan_neg_pi_div_two
        have hev : ∀ᶠ z in 𝓝[>] (-(Real.pi / 2)),
            (Real.tan z : EReal) = f z := by
          filter_upwards [eventually_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hpi)] with z hz1 hz2
          dsimp [f]
          have hz1' : -(Real.pi / 2) < z := hz1
          have hz2' : z < Real.pi / 2 := hz2
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hz1')),
            ite_eq_left_iff.mpr (fun h ↦ absurd hz2' h)]
        exact ht.congr' hev
    · rcases lt_trichotomy x (Real.pi / 2) with hx_lt2 | rfl | hx_gt2
      · have hcos_ne : Real.cos x ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨hx_gt, hx_lt2⟩).ne'
        have htan_cont : ContinuousAt Real.tan x :=
          Real.continuousAt_tan.mpr hcos_ne
        have hev : ∀ᶠ z in 𝓝 x, (Real.tan z : EReal) = f z := by
          filter_upwards [isOpen_Ioo.eventually_mem ⟨hx_gt, hx_lt2⟩] with z ⟨hz1, hz2⟩
          dsimp [f]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hz1)),
            ite_eq_left_iff.mpr (fun h ↦ absurd hz2 h)]
        exact (continuous_coe_real_ereal.continuousAt.comp htan_cont).congr hev
      · rw [ContinuousAt]
        have hf_pos_pi : f (Real.pi / 2) = ⊤ := by
          dsimp [f]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hpi)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _))]
        rw [hf_pos_pi, ← nhdsLT_sup_nhdsGE (Real.pi / 2)]
        refine Filter.Tendsto.sup ?_ ?_
        · have ht : Tendsto (fun z : ℝ ↦ (Real.tan z : EReal)) (𝓝[<] (Real.pi / 2)) (𝓝 ⊤) :=
            EReal.tendsto_coe_atTop.comp Real.tendsto_tan_pi_div_two
          have hev : ∀ᶠ z in 𝓝[<] (Real.pi / 2), (Real.tan z : EReal) = f z := by
            filter_upwards [eventually_mem_nhdsWithin,
              mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hpi)] with z hz1 hz2
            dsimp [f]
            have hz1' : z < Real.pi / 2 := hz1
            have hz2' : -(Real.pi / 2) < z := hz2
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hz2')),
              ite_eq_left_iff.mpr (fun h ↦ absurd hz1' h)]
          exact ht.congr' hev
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_mem_nhdsWithin] with z hz
          dsimp [f]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (hpi.trans_le hz))),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_ge hz))]
      · have hev : ∀ᶠ z in 𝓝 x, f z = ⊤ := by
          filter_upwards [isOpen_Ioi.eventually_mem hx_gt2] with z hz
          dsimp [f]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (hpi.trans hz))),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hz))]
        exact continuousAt_const.congr (EventuallyEq.symm hev)
  have hΦ : TendstoContMap (fun _ ↦ Φ) Φ := fun y yk hyk ↦ by
    rw [tendstoPK_iff_subset]
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨φ, xj, hφ, hxj, hmem⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hz
      have heq : xj = fun j ↦ yk (φ j) := funext fun j ↦ hmem j
      rw [heq] at hxj
      exact tendsto_nhds_unique hxj (hyk.comp hφ.tendsto_atTop)
    · rw [TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto]
      have hz_eq : z = y := hz
      subst hz_eq
      exact ⟨yk, hyk, Eventually.of_forall fun _ ↦ rfl⟩
  have helb : IsElb (fun _ : ℕ ↦ Φ) := fun y yk hyk ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hyk.eventually (Metric.ball_mem_nhds y zero_lt_one))
    refine ⟨N, (Metric.isBounded_ball (x := y) (r := 1)).subset ?_⟩
    rintro z hz
    simp only [mem_iUnion, exists_prop] at hz
    obtain ⟨k, hk, hzk⟩ := hz
    have hzy : z = yk k := hzk
    rw [hzy]
    exact hN k hk
  have hv : ∀ y : ℝ, valueFn u Φ y = f y := fun y ↦
    le_antisymm (iSup₂_le fun x hx ↦ by rw [show x = y from hx])
      (le_valueFn (u := u) (Φ := Φ) (show y ∈ Φ y from rfl))
  have hS : ∀ y : ℝ, solMap u Φ y = {y} := fun y ↦ by
    ext x
    simp only [mem_solMap_iff, hv y, Φ, u, mem_singleton_iff]
    exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, by rw [hx]⟩⟩
  exact ⟨hf_cont, hΦ, helb, hv, hS⟩

/-- Necessity of inner semicontinuity of the feasible mapping for lower semicontinuity of the
value function: for the continuous objective $u(x, y) = x$ and the compact-valued, outer
semicontinuous multifunction $\Phi(y) = [0, 2]$ at $y = 0$ and $[0, 1]$ for $y \ne 0$, the
mapping $\Phi$ fails to be inner semicontinuous, $v(0) = 2$ while $v(y) = 1$ for $y \ne 0$, and
$v$ is not lower semicontinuous. -/
theorem remark_cor_berge_not_isc :
    let u : ℝ → ℝ → EReal := fun x _ ↦ (x : EReal)
    let Φ : ℝ → Set ℝ := fun y ↦ if y = 0 then Set.Icc 0 2 else Set.Icc 0 1
    Continuous (fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
    IsCompactValued Φ ∧
    IsOsc Φ ∧
    ¬ IsIsc Φ ∧
    (∀ y : ℝ, valueFn u Φ y = if y = 0 then (2 : EReal) else 1) ∧
    ¬ LowerSemicontinuous (valueFn u Φ) := by
  intro u Φ
  have hu : Continuous (fun p : ℝ × ℝ ↦ u p.1 p.2) :=
    continuous_coe_real_ereal.comp continuous_fst
  have hcomp : IsCompactValued Φ := fun y ↦ by
    dsimp [Φ]; split_ifs <;> exact isCompact_Icc
  have hosc_g : ∀ y : ℝ, gLimsup (fun _ ↦ Φ) y ⊆ Φ y := fun y x hx ↦ by
    obtain ⟨φ, yk, xk, -, hyk, hxk, hmem⟩ := mem_gLimsup_iff_exists_subseq.mp hx
    have h0 : (0 : ℝ) ≤ x :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hxk (Eventually.of_forall fun j ↦ by
        have hj := hmem j; dsimp [Φ] at hj; split_ifs at hj <;> exact hj.1)
    dsimp [Φ]; split_ifs with hy
    · have h2 : x ≤ 2 := le_of_tendsto hxk (Eventually.of_forall fun j ↦ by
        have hj := hmem j; dsimp [Φ] at hj; split_ifs at hj <;> linarith [hj.2])
      exact ⟨h0, h2⟩
    · have hev : ∀ᶠ j in atTop, yk j ≠ 0 := hyk.eventually_ne hy
      have h1 : x ≤ 1 := le_of_tendsto hxk (hev.mono fun j hj ↦ by
        have hm := hmem j; dsimp [Φ] at hm
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)] at hm; exact hm.2)
      exact ⟨h0, h1⟩
  have hosc : IsOsc Φ := isOsc_iff_gLimsup_const.mpr hosc_g
  have hnot_isc : ¬ IsIsc Φ := by
    intro hisc
    have hc := hisc 0 (fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
      tendsto_one_div_add_atTop_nhds_zero_nat (show (2 : ℝ) ∈ Φ 0 from by simp [Φ])
    obtain ⟨xk, hxk, hev⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hc
    have hle1 : ∀ᶠ k in atTop, xk k ≤ 1 := hev.mono fun k hk ↦ by
      have hne : (1 / ((k : ℝ) + 1) : ℝ) ≠ 0 := by positivity
      dsimp [Φ] at hk; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hk; exact hk.2
    have h21 : (2 : ℝ) ≤ 1 := le_of_tendsto hxk hle1
    norm_num at h21
  have hv : ∀ y : ℝ, valueFn u Φ y = if y = 0 then (2 : EReal) else 1 := fun y ↦ by
    by_cases hy : y = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
      have hΦy : Φ y = Set.Icc 0 2 := by
        dsimp [Φ]; exact ite_eq_left_iff.mpr (fun h ↦ absurd hy h)
      refine le_antisymm (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
      · rw [hΦy] at hx; exact hx.2
      · refine le_valueFn (u := u) (Φ := Φ) (y := y) (x := 2)
          (by rw [hΦy]; exact ⟨by norm_num, le_rfl⟩)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]
      have hΦy : Φ y = Set.Icc 0 1 := by
        dsimp [Φ]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hy)
      refine le_antisymm (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
      · rw [hΦy] at hx; exact hx.2
      · refine le_valueFn (u := u) (Φ := Φ) (y := y) (x := 1)
          (by rw [hΦy]; exact ⟨zero_le_one, le_rfl⟩)
  have hnot_lsc : ¬ LowerSemicontinuous (valueFn u Φ) := by
    intro hlsc
    have hle := hlsc.le_liminf 0
    have ht : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcomp_le := hle.trans (ht.liminf_le_liminf_comp (u := valueFn u Φ))
    have hval_k : (valueFn u Φ ∘ fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) = fun _ ↦ (1 : EReal) :=
      funext fun k ↦ by
        have hne : (1 / ((k : ℝ) + 1) : ℝ) ≠ 0 := by positivity
        dsimp [Function.comp_def]
        rw [hv, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    rw [hval_k, liminf_const, hv 0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hcomp_le
    norm_num at hcomp_le
  exact ⟨hu, hcomp, hosc, hnot_isc, hv, hnot_lsc⟩

/-- Failure of inner semicontinuity (and hence continuity) of the solution mapping under the full
hypotheses of Berge's maximum theorem: for the continuous objective $u(x, y) = |xy|$ and the
proper, continuous, locally bounded feasible mapping $\Phi(y) \equiv [-1, 1]$, one has
$v(y) = |y|$ for all $y \in \mathbb{R}$, $S(y) = \{-1, 1\}$ for $y \ne 0$, and
$S(0) = [-1, 1]$; in particular $0 \in S(0)$, $S(0) \not\subseteq \liminf_k S(1 / (k + 1))$, and
$S$ is neither inner semicontinuous nor continuous. -/
theorem remark_cor_berge_solMap_not_isc :
    let u : ℝ → ℝ → EReal := fun x y ↦ ((|x * y| : ℝ) : EReal)
    let Φ : ℝ → Set ℝ := fun _ ↦ Set.Icc (-1) 1
    IsProperMap Φ ∧
    Continuous (fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
    IsContinuousMap Φ ∧
    IsLocallyBoundedMap Φ ∧
    (∀ y : ℝ, valueFn u Φ y = ((|y| : ℝ) : EReal)) ∧
    (∀ y : ℝ, y ≠ 0 → solMap u Φ y = {-1, 1}) ∧
    solMap u Φ 0 = Set.Icc (-1) 1 ∧
    (0 : ℝ) ∈ solMap u Φ 0 ∧
    ¬ (solMap u Φ 0 ⊆
      TopologicalSpace.seqSetLiminf (fun k : ℕ ↦ solMap u Φ (1 / ((k : ℝ) + 1)))) ∧
    ¬ IsIsc (solMap u Φ) ∧
    ¬ IsContinuousMap (solMap u Φ) := by
  intro u Φ
  have hprop : IsProperMap Φ := isProperMap_iff.mpr ⟨0, 0, by norm_num, by norm_num⟩
  have hu : Continuous (fun p : ℝ × ℝ ↦ u p.1 p.2) :=
    continuous_coe_real_ereal.comp (continuous_abs.comp (continuous_fst.mul continuous_snd))
  have hcontΦ : IsContinuousMap Φ :=
    isContinuousMap_iff_tendstoContMap_const.mpr fun y yk _ ↦
      ⟨by simp [Φ, TopologicalSpace.seqSetLimsup_const, isClosed_Icc.closure_eq],
        by simp [Φ, TopologicalSpace.seqSetLiminf_const, isClosed_Icc.closure_eq]⟩
  have hlbΦ : IsLocallyBoundedMap Φ := fun _ ↦
    ⟨Set.univ, univ_mem,
      (Metric.isBounded_Icc (-1 : ℝ) 1).subset (iUnion₂_subset fun _ _ ↦ Subset.rfl)⟩
  have hv : ∀ y : ℝ, valueFn u Φ y = ((|y| : ℝ) : EReal) := fun y ↦ by
    refine le_antisymm (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg y) (abs_le.mpr hx)
    · calc ((|y| : ℝ) : EReal) = u 1 y := by simp [u]
        _ ≤ valueFn u Φ y :=
            le_valueFn (u := u) (Φ := Φ) (show (1 : ℝ) ∈ Φ y from ⟨by norm_num, le_rfl⟩)
  have hS_ne : ∀ y : ℝ, y ≠ 0 → solMap u Φ y = {-1, 1} := fun y hy ↦ by
    ext x
    simp only [mem_solMap_iff, hv y, u, Φ, EReal.coe_eq_coe_iff, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨_, hxy⟩
      rw [abs_mul] at hxy
      have hx1 : |x| = 1 :=
        mul_right_cancel₀ (abs_ne_zero.mpr hy) (hxy.trans (one_mul |y|).symm)
      rcases abs_eq zero_le_one |>.mp hx1 with rfl | rfl <;> [right; left] <;> rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨le_rfl, by norm_num⟩, by simp⟩
      · exact ⟨⟨by norm_num, le_rfl⟩, by simp⟩
  have hS_zero : solMap u Φ 0 = Set.Icc (-1) 1 := by
    ext x
    rw [mem_solMap_iff, hv 0]
    simp [u, Φ]
  have h0_mem : (0 : ℝ) ∈ solMap u Φ 0 := by
    rw [hS_zero]; exact ⟨by norm_num, by norm_num⟩
  have hnot_sub : ¬ (solMap u Φ 0 ⊆
      TopologicalSpace.seqSetLiminf (fun k : ℕ ↦ solMap u Φ (1 / ((k : ℝ) + 1)))) := by
    intro hsub
    have heq : (fun k : ℕ ↦ solMap u Φ (1 / ((k : ℝ) + 1))) = fun _ ↦ ({-1, 1} : Set ℝ) :=
      funext fun k ↦ hS_ne _ (by positivity)
    have h0_lim : (0 : ℝ) ∈ TopologicalSpace.seqSetLiminf (fun _ : ℕ ↦ ({-1, 1} : Set ℝ)) := by
      rw [← heq]; exact hsub h0_mem
    have hcl : IsClosed ({-1, 1} : Set ℝ) := isClosed_singleton.union isClosed_singleton
    rw [TopologicalSpace.seqSetLiminf_const, hcl.closure_eq] at h0_lim
    rcases h0_lim with h | h <;> norm_num at h
  have hnot_isc : ¬ IsIsc (solMap u Φ) := fun hisc ↦
    hnot_sub (hisc 0 (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hnot_cont : ¬ IsContinuousMap (solMap u Φ) := fun hcont ↦
    hnot_isc hcont.2
  exact ⟨hprop, hu, hcontΦ, hlbΦ, hv, hS_ne, hS_zero, h0_mem, hnot_sub, hnot_isc, hnot_cont⟩

/-! ### Tent Multifunction: Graphical vs. Pointwise Convergence -/

private noncomputable def tentTopFn (k : ℕ) (y : ℝ) : ℝ :=
  if y ≤ 1 - 1 / ((k : ℝ) + 1) then 1
  else if y ≤ 1 - 1 / (2 * ((k : ℝ) + 1)) then
    2 * ((k : ℝ) + 1) * y - 2 * ((k : ℝ) + 1) + 3
  else -2 * ((k : ℝ) + 1) * y + 2 * ((k : ℝ) + 1) + 1

private lemma tentTopFn_bounds (k : ℕ) {y : ℝ} (hy1 : y ≤ 1) :
    1 ≤ tentTopFn k y ∧ tentTopFn k y ≤ 2 := by
  dsimp [tentTopFn]
  split_ifs with h1 h2
  · exact ⟨le_rfl, by norm_num⟩
  · have hsub1 : ((k : ℝ) + 1) * (1 - y) ≥ 1 / 2 := by
      have : 1 - y ≥ 1 / (2 * ((k : ℝ) + 1)) := by linarith
      nlinarith [mul_div_cancel₀ (1 : ℝ) (by positivity : (2 * ((k : ℝ) + 1)) ≠ 0)]
    have hsub2 : ((k : ℝ) + 1) * (1 - y) ≤ 1 := by
      have : 1 - y < 1 / ((k : ℝ) + 1) := by linarith
      nlinarith [mul_div_cancel₀ (1 : ℝ) (by positivity : ((k : ℝ) + 1) ≠ 0)]
    constructor <;> nlinarith
  · have hsub : ((k : ℝ) + 1) * (1 - y) < 1 / 2 := by
      have : 1 - y < 1 / (2 * ((k : ℝ) + 1)) := by linarith
      nlinarith [mul_div_cancel₀ (1 : ℝ) (by positivity : (2 * ((k : ℝ) + 1)) ≠ 0)]
    have hnn : 0 ≤ ((k : ℝ) + 1) * (1 - y) := by nlinarith
    constructor <;> nlinarith

private lemma tentTopFn_eventually_one {y : ℝ} (hy1 : y < 1) :
    ∀ᶠ k in atTop, tentTopFn k y = 1 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (1 - y))
  refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
  have hy_le : y ≤ 1 - 1 / ((k : ℝ) + 1) := by
    have hk1 : 1 / (1 - y) < (k : ℝ) + 1 :=
      lt_of_lt_of_le hK (by exact_mod_cast Nat.le_succ_of_le hk)
    have h1y : 0 < 1 - y := sub_pos.mpr hy1
    have hdiv : 1 / ((k : ℝ) + 1) ≤ 1 - y :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
        (by nlinarith [div_mul_cancel₀ (1 : ℝ) h1y.ne'])
    linarith
  dsimp [tentTopFn]
  exact ite_eq_left_iff.mpr (fun h ↦ absurd hy_le h)

private lemma tentTopFn_at_one (k : ℕ) : tentTopFn k 1 = 1 := by
  dsimp [tentTopFn]
  split_ifs with h1 h2
  · linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  · linarith [show (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) by positivity]
  · ring

private lemma tentTopFn_peak (k : ℕ) : tentTopFn k (1 - 1 / (2 * ((k : ℝ) + 1))) = 2 := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : ¬ (1 - 1 / (2 * ((k : ℝ) + 1)) ≤ 1 - 1 / ((k : ℝ) + 1)) := by
    have : 1 / (2 * ((k : ℝ) + 1)) < 1 / ((k : ℝ) + 1) := by
      rw [div_lt_div_iff₀ (by positivity) hk]; linarith
    linarith
  dsimp [tentTopFn]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
  have hmul : 2 * ((k : ℝ) + 1) * (1 - 1 / (2 * ((k : ℝ) + 1))) = 2 * ((k : ℝ) + 1) - 1 := by
    field_simp
  rw [hmul]
  norm_num

private lemma tentPeak_tendsto :
    Tendsto (fun k : ℕ ↦ 1 - 1 / (2 * ((k : ℝ) + 1))) atTop (𝓝 1) := by
  have hd : Tendsto (fun k : ℕ ↦ 1 / (2 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) + 1)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦
        ⟨Nat.ceil (max (b / 2) 0), fun k hk ↦ by
          have hk' : b / 2 ≤ (k : ℝ) := (le_max_left _ _).trans (Nat.ceil_le.mp hk)
          linarith⟩
    exact tendsto_const_nhds.div_atTop hmul
  have : Tendsto (fun k : ℕ ↦ 1 - 1 / (2 * ((k : ℝ) + 1))) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hd
  simpa using this

private lemma tentPeak_mem_Icc (k : ℕ) :
    0 ≤ 1 - 1 / (2 * ((k : ℝ) + 1)) ∧ 1 - 1 / (2 * ((k : ℝ) + 1)) ≤ 1 := by
  refine ⟨?_, by linarith [show (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) by positivity]⟩
  have : 1 / (2 * ((k : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  linarith

private lemma tent_tendstoGraph :
    TendstoGraph
      (fun k y ↦ if 0 ≤ y ∧ y ≤ 1 then Set.Icc 0 (tentTopFn k y) else ∅)
      (fun y ↦ if 0 ≤ y ∧ y < 1 then Set.Icc 0 1 else if y = 1 then Set.Icc 0 2 else ∅) := by
  let Φk : ℕ → ℝ → Set ℝ := fun k y ↦ if 0 ≤ y ∧ y ≤ 1 then Set.Icc 0 (tentTopFn k y) else ∅
  let Φtilde : ℝ → Set ℝ := fun y ↦
    if 0 ≤ y ∧ y < 1 then Set.Icc 0 1 else if y = 1 then Set.Icc 0 2 else ∅
  have hsup : ∀ y : ℝ, gLimsup Φk y ⊆ Φtilde y := fun y x hx ↦ by
    obtain ⟨φ, yk, xj, hφ, hyk, hxj, hmem⟩ := mem_gLimsup_iff_exists_subseq.mp hx
    have hy_01 : ∀ j, 0 ≤ yk j ∧ yk j ≤ 1 := fun j ↦ by
      by_contra hnot
      have hmemj := hmem j
      dsimp [Φk] at hmemj
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at hmemj
      exact hmemj
    have hy0 : 0 ≤ y :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hyk (Eventually.of_forall fun j ↦ (hy_01 j).1)
    have hy1 : y ≤ 1 := le_of_tendsto hyk (Eventually.of_forall fun j ↦ (hy_01 j).2)
    have hx0 : 0 ≤ x :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hxj (Eventually.of_forall fun j ↦ by
        have hmemj := hmem j
        dsimp [Φk] at hmemj
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hy_01 j) h)] at hmemj
        exact hmemj.1)
    rcases eq_or_lt_of_le hy1 with rfl | hylt
    · have hx2 : x ≤ 2 := le_of_tendsto hxj (Eventually.of_forall fun j ↦ by
        have hmemj := hmem j
        dsimp [Φk] at hmemj
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hy_01 j) h)] at hmemj
        exact hmemj.2.trans (tentTopFn_bounds (φ j) (hy_01 j).2).2)
      dsimp [Φtilde]
      rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      exact ⟨hx0, hx2⟩
    · let c : ℝ := (y + 1) / 2
      have hc_lt : c < 1 := by dsimp [c]; linarith
      have hy_c : ∀ᶠ j in atTop, yk j < c :=
        hyk.eventually (Iio_mem_nhds (by dsimp [c]; linarith))
      have hev_top : ∀ᶠ j in atTop, tentTopFn (φ j) (yk j) = 1 := by
        obtain ⟨K, hK⟩ := exists_nat_gt (1 / (1 - c))
        filter_upwards [hy_c, eventually_ge_atTop K] with j hjc hjK
        have hk_ge : K ≤ φ j := hjK.trans (hφ.id_le j)
        have h1c : 0 < 1 - c := sub_pos.mpr hc_lt
        have hk1 : 1 / (1 - c) < (φ j : ℝ) + 1 :=
          lt_of_lt_of_le hK (by exact_mod_cast Nat.le_succ_of_le hk_ge)
        have hdiv : 1 / ((φ j : ℝ) + 1) ≤ 1 - c :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < (φ j : ℝ) + 1)).mpr
            (by nlinarith [div_mul_cancel₀ (1 : ℝ) h1c.ne'])
        have hle : yk j ≤ 1 - 1 / ((φ j : ℝ) + 1) := by linarith
        dsimp [tentTopFn]
        exact ite_eq_left_iff.mpr (fun h ↦ absurd hle h)
      have hx1 : x ≤ 1 := le_of_tendsto hxj (hev_top.mono fun j hj ↦ by
        have hmemj := hmem j
        dsimp [Φk] at hmemj
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hy_01 j) h), hj] at hmemj
        exact hmemj.2)
      dsimp [Φtilde]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hy0, hylt⟩ h)]
      exact ⟨hx0, hx1⟩
  have hinf : ∀ y : ℝ, Φtilde y ⊆ gLiminf Φk y := fun y x hx ↦ by
    dsimp [Φtilde] at hx
    split_ifs at hx with h1 h2
    · have hev : ∀ᶠ k in atTop, x ∈ Φk k y := by
        filter_upwards [tentTopFn_eventually_one h1.2] with k hk
        dsimp [Φk]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h1.1, h1.2.le⟩ h), hk]
        exact hx
      exact mem_gLiminf_iff_exists_seq.mpr
        ⟨fun _ ↦ y, fun _ ↦ x, tendsto_const_nhds, tendsto_const_nhds, hev⟩
    · subst h2
      have hev : ∀ k : ℕ, x ∈ Φk k (1 - 1 / (2 * ((k : ℝ) + 1))) := fun k ↦ by
        dsimp [Φk]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (tentPeak_mem_Icc k) h), tentTopFn_peak k]
        exact hx
      exact mem_gLiminf_iff_exists_seq.mpr
        ⟨fun k ↦ 1 - 1 / (2 * ((k : ℝ) + 1)), fun _ ↦ x, tentPeak_tendsto, tendsto_const_nhds,
          Eventually.of_forall hev⟩
    · exact False.elim hx
  exact ⟨fun y ↦ subset_antisymm ((gLiminf_subset_gLimsup Φk y).trans (hsup y)) (hinf y),
    fun y ↦ subset_antisymm ((hinf y).trans (gLiminf_subset_gLimsup Φk y)) (hsup y)⟩

private lemma tent_tendstoPK (y : ℝ) :
    TendstoPK
      (fun k ↦ if 0 ≤ y ∧ y ≤ 1 then Set.Icc 0 (tentTopFn k y) else ∅)
      (if 0 ≤ y ∧ y ≤ 1 then Set.Icc 0 1 else ∅) := by
  let Φk : ℕ → ℝ → Set ℝ := fun k z ↦ if 0 ≤ z ∧ z ≤ 1 then Set.Icc 0 (tentTopFn k z) else ∅
  by_cases hy : 0 ≤ y ∧ y ≤ 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
    have hev_top : ∀ᶠ k in atTop, Φk k y = Set.Icc 0 1 := by
      rcases eq_or_lt_of_le hy.2 with rfl | hylt
      · refine Eventually.of_forall fun k ↦ ?_
        dsimp [Φk]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨zero_le_one, le_rfl⟩ h), tentTopFn_at_one k]
      · filter_upwards [tentTopFn_eventually_one hylt] with k hk
        dsimp [Φk]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h), hk]
    rw [tendstoPK_iff_subset]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨φ, xj, hφ, hxj, hmem⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hx
      obtain ⟨K, hK⟩ := eventually_atTop.mp hev_top
      have hev_j : ∀ᶠ j in atTop, xj j ∈ Set.Icc (0 : ℝ) 1 :=
        (eventually_atTop.mpr ⟨K, fun j hj ↦ hK (φ j) (hj.trans (hφ.id_le j))⟩).mono
          fun j hj ↦ by
            have := hmem j
            change xj j ∈ Φk (φ j) y at this
            rwa [hj] at this
      exact isClosed_Icc.mem_of_tendsto hxj hev_j
    · exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
        ⟨fun _ ↦ x, tendsto_const_nhds, hev_top.mono fun k hk ↦ by
          change x ∈ Φk k y
          rw [hk]; exact hx⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]
    have heq_empty : (fun k ↦ if 0 ≤ y ∧ y ≤ 1 then Set.Icc 0 (tentTopFn k y) else ∅) =
        fun _ ↦ (∅ : Set ℝ) := funext fun _ ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hy)
    rw [heq_empty, tendstoPK_iff_subset]
    simp [TopologicalSpace.seqSetLimsup_const, TopologicalSpace.seqSetLiminf_const]

/-- Tent multifunction construction comparing graphical and pointwise Painlevé–Kuratowski
convergence for $u(x, y) = x$ and $\Phi^k(y) = [0, b_k(y)]$ on $[0, 1]$ (empty outside $[0, 1]$),
where $b_k$ is piecewise linear on $[0, 1]$, equal to $1$ on $[0, 1 - 1 / (k + 1)]$ and at
$y = 1$, and peaking at $2$ at $y = 1 - 1 / (2(k + 1))$:
- $\{\Phi^k\}$ is eventually locally bounded and converges graphically to $\widetilde{\Phi}$
  ($[0, 1]$ on $[0, 1)$, $[0, 2]$ at $1$, empty elsewhere), so $v^k \xrightarrow{h} \widetilde{v}$,
  yet $1 \in (g\text{-}\limsup_k S^k)(1) \setminus \widetilde{S}(1)$ and
  $g\text{-}\limsup_k S^k \not\subseteq \widetilde{S}$;
- $\Phi^k(y) \to \widehat{\Phi}(y)$ pointwise in the Painlevé–Kuratowski sense ($\widehat{\Phi}$
  equal to $[0, 1]$ on $[0, 1]$ and empty elsewhere), yet
  $h\text{-}\limsup_k v^k \not\le \widehat{v}$ (so $v^k \not\xrightarrow{h} \widehat{v}$),
  $2 \in (g\text{-}\limsup_k S^k)(1) \setminus \widehat{S}(1)$, and
  $g\text{-}\limsup_k S^k \not\subseteq \widehat{S}$. -/
theorem remark_MT1_tent :
    let tentTop : ℕ → ℝ → ℝ := fun k y ↦
      if y ≤ 1 - 1 / ((k : ℝ) + 1) then 1
      else if y ≤ 1 - 1 / (2 * ((k : ℝ) + 1)) then
        2 * ((k : ℝ) + 1) * y - 2 * ((k : ℝ) + 1) + 3
      else -2 * ((k : ℝ) + 1) * y + 2 * ((k : ℝ) + 1) + 1
    let Φk : ℕ → ℝ → Set ℝ := fun k y ↦ if 0 ≤ y ∧ y ≤ 1 then Set.Icc 0 (tentTop k y) else ∅
    let Φtilde : ℝ → Set ℝ := fun y ↦
      if 0 ≤ y ∧ y < 1 then Set.Icc 0 1 else if y = 1 then Set.Icc 0 2 else ∅
    let Φhat : ℝ → Set ℝ := fun y ↦ if 0 ≤ y ∧ y ≤ 1 then Set.Icc 0 1 else ∅
    let u : ℝ → ℝ → EReal := fun x _ ↦ (x : EReal)
    TendstoGraph Φk Φtilde ∧
    IsElb Φk ∧
    (∀ y : ℝ, TendstoPK (fun k ↦ Φk k y) (Φhat y)) ∧
    TendstoHypo (fun k ↦ valueFn u (Φk k)) (valueFn u Φtilde) ∧
    (1 : ℝ) ∈ gLimsup (fun k ↦ solMap u (Φk k)) 1 ∧
    (1 : ℝ) ∉ solMap u Φtilde 1 ∧
    ¬ (∀ y, gLimsup (fun k ↦ solMap u (Φk k)) y ⊆ solMap u Φtilde y) ∧
    ¬ (hLimsup (fun k ↦ valueFn u (Φk k)) ≤ valueFn u Φhat) ∧
    ¬ TendstoHypo (fun k ↦ valueFn u (Φk k)) (valueFn u Φhat) ∧
    (2 : ℝ) ∈ gLimsup (fun k ↦ solMap u (Φk k)) 1 ∧
    (2 : ℝ) ∉ solMap u Φhat 1 ∧
    ¬ (∀ y, gLimsup (fun k ↦ solMap u (Φk k)) y ⊆ solMap u Φhat y) := by
  intro tentTop Φk Φtilde Φhat u
  have htent_eq : tentTop = tentTopFn := rfl
  have hgraph : TendstoGraph Φk Φtilde := tent_tendstoGraph
  have helb : IsElb Φk := fun _ _ _ ↦ by
    refine ⟨0, Metric.isBounded_Icc (0 : ℝ) 2 |>.subset ?_⟩
    rintro x hx
    obtain ⟨k, -, hxk⟩ := mem_iUnion₂.mp hx
    dsimp [Φk] at hxk
    split_ifs at hxk with hy
    · exact ⟨hxk.1, hxk.2.trans (tentTopFn_bounds k hy.2).2⟩
    · exact False.elim hxk
  have hpointwise : ∀ y : ℝ, TendstoPK (fun k ↦ Φk k y) (Φhat y) := tent_tendstoPK
  have hu : TendstoCont (fun _ (p : ℝ × ℝ) ↦ u p.1 p.2) (fun p : ℝ × ℝ ↦ u p.1 p.2) := by
    rintro ⟨x, y⟩ pk hpk
    exact EReal.tendsto_coe.mpr (continuous_fst.continuousAt.tendsto.comp hpk)
  have hhypo : TendstoHypo (fun k ↦ valueFn u (Φk k)) (valueFn u Φtilde) :=
    (theorem_MT1_b hu hgraph helb).1.1
  have hS_k : ∀ k y, 0 ≤ y → y ≤ 1 → solMap u (Φk k) y = {tentTop k y} := fun k y hy0 hy1 ↦ by
    have hmem_top : tentTop k y ∈ Φk k y := by
      dsimp [Φk]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hy0, hy1⟩ h), htent_eq]
      exact ⟨by linarith [(tentTopFn_bounds k hy1).1], le_rfl⟩
    have hval : valueFn u (Φk k) y = (tentTop k y : EReal) := by
      refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (le_valueFn (u := u) (Φ := Φk k) hmem_top)
      dsimp [Φk] at hx
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hy0, hy1⟩ h)] at hx
      exact EReal.coe_le_coe_iff.mpr hx.2
    ext x
    simp only [mem_solMap_iff, hval, u, EReal.coe_eq_coe_iff, mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hmem_top, h⟩⟩
  have hS_tilde_1 : solMap u Φtilde 1 = {2} := by
    have hΦ1 : Φtilde 1 = Set.Icc 0 2 := by
      dsimp [Φtilde]
      rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hval1 : valueFn u Φtilde 1 = (2 : EReal) := by
      refine le_antisymm (iSup₂_le fun x hx ↦ ?_) ?_
      · rw [hΦ1] at hx; exact EReal.coe_le_coe_iff.mpr hx.2
      · exact le_valueFn (u := u) (Φ := Φtilde)
          (show (2 : ℝ) ∈ Φtilde 1 by rw [hΦ1]; exact ⟨by norm_num, le_rfl⟩)
    ext x
    simp only [mem_solMap_iff, hval1, hΦ1, u, mem_singleton_iff]
    constructor
    · rintro ⟨_, h⟩; exact EReal.coe_eq_coe_iff.mp h
    · rintro rfl; exact ⟨⟨by norm_num, le_rfl⟩, rfl⟩
  have hval_hat_1 : valueFn u Φhat 1 = (1 : EReal) := by
    have hΦ1 : Φhat 1 = Set.Icc 0 1 := by
      dsimp [Φhat]; exact ite_eq_left_iff.mpr (fun h ↦ absurd ⟨zero_le_one, le_rfl⟩ h)
    refine le_antisymm (iSup₂_le fun x hx ↦ ?_) ?_
    · rw [hΦ1] at hx; exact EReal.coe_le_coe_iff.mpr hx.2
    · exact le_valueFn (u := u) (Φ := Φhat)
        (show (1 : ℝ) ∈ Φhat 1 by rw [hΦ1]; exact ⟨zero_le_one, le_rfl⟩)
  have hS_hat_1 : solMap u Φhat 1 = {1} := by
    have hΦ1 : Φhat 1 = Set.Icc 0 1 := by
      dsimp [Φhat]; exact ite_eq_left_iff.mpr (fun h ↦ absurd ⟨zero_le_one, le_rfl⟩ h)
    ext x
    simp only [mem_solMap_iff, hval_hat_1, hΦ1, u, mem_singleton_iff]
    constructor
    · rintro ⟨_, h⟩; exact EReal.coe_eq_coe_iff.mp h
    · rintro rfl; exact ⟨⟨zero_le_one, le_rfl⟩, rfl⟩
  have h1_in : (1 : ℝ) ∈ gLimsup (fun k ↦ solMap u (Φk k)) 1 := by
    have ht : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      have : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using this
    refine mem_gLimsup_iff_exists_subseq.mpr
      ⟨id, fun k ↦ 1 - 1 / ((k : ℝ) + 1), fun _ ↦ 1, strictMono_id, ht, tendsto_const_nhds,
        fun k ↦ ?_⟩
    have hk0 : 0 ≤ 1 - 1 / ((k : ℝ) + 1) := by
      have : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ k by positivity]
      linarith
    have hk1 : 1 - 1 / ((k : ℝ) + 1) ≤ 1 := by
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have hleft : tentTop k (1 - 1 / ((k : ℝ) + 1)) = 1 := by
      dsimp [tentTop]; exact ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)
    change (1 : ℝ) ∈ solMap u (Φk k) (1 - 1 / ((k : ℝ) + 1))
    rw [hS_k k _ hk0 hk1, hleft]
    rfl
  have h1_not : (1 : ℝ) ∉ solMap u Φtilde 1 := by rw [hS_tilde_1]; norm_num
  have hnot_sub_tilde : ¬ (∀ y, gLimsup (fun k ↦ solMap u (Φk k)) y ⊆ solMap u Φtilde y) :=
    fun h ↦ h1_not (h 1 h1_in)
  have h2_in : (2 : ℝ) ∈ gLimsup (fun k ↦ solMap u (Φk k)) 1 := by
    refine mem_gLimsup_iff_exists_subseq.mpr
      ⟨id, fun k ↦ 1 - 1 / (2 * ((k : ℝ) + 1)), fun _ ↦ 2, strictMono_id, tentPeak_tendsto,
        tendsto_const_nhds, fun k ↦ ?_⟩
    obtain ⟨hk0, hk1⟩ := tentPeak_mem_Icc k
    change (2 : ℝ) ∈ solMap u (Φk k) (1 - 1 / (2 * ((k : ℝ) + 1)))
    rw [hS_k k _ hk0 hk1, htent_eq, tentTopFn_peak k]
    rfl
  have h2_not : (2 : ℝ) ∉ solMap u Φhat 1 := by rw [hS_hat_1]; norm_num
  have hnot_sub_hat : ¬ (∀ y, gLimsup (fun k ↦ solMap u (Φk k)) y ⊆ solMap u Φhat y) :=
    fun h ↦ h2_not (h 1 h2_in)
  have hnot_h : ¬ (hLimsup (fun k ↦ valueFn u (Φk k)) ≤ valueFn u Φhat) := by
    intro hle
    have hlim := hLimsup_le_iff.mp hle 1 (fun k : ℕ ↦ 1 - 1 / (2 * ((k : ℝ) + 1))) tentPeak_tendsto
    have hval_seq : (fun k : ℕ ↦ valueFn u (Φk k) (1 - 1 / (2 * ((k : ℝ) + 1)))) =
        fun _ ↦ (2 : EReal) := funext fun k ↦ by
      have hk := tentPeak_mem_Icc k
      have hmem2 : (2 : ℝ) ∈ Φk k (1 - 1 / (2 * ((k : ℝ) + 1))) := by
        dsimp [Φk]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), htent_eq, tentTopFn_peak k]
        exact ⟨by norm_num, le_rfl⟩
      refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (le_valueFn (u := u) (Φ := Φk k) hmem2)
      dsimp [Φk] at hx
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), htent_eq, tentTopFn_peak k] at hx
      exact EReal.coe_le_coe_iff.mpr hx.2
    rw [hval_seq, limsup_const, hval_hat_1] at hlim
    norm_num at hlim
  have hnot_hypo : ¬ TendstoHypo (fun k ↦ valueFn u (Φk k)) (valueFn u Φhat) := fun h ↦
    hnot_h (tendstoHypo_iff_le_hLiminf_and_hLimsup_le.mp h).2
  exact ⟨hgraph, helb, hpointwise, hhypo, h1_in, h1_not, hnot_sub_tilde, hnot_h, hnot_hypo,
    h2_in, h2_not, hnot_sub_hat⟩

end Papers.arxiv_2608_25789
