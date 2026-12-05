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

public import Papers.arxiv_2608_25789.FeasibleMaps
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Main Stability Results for Parametric Optimization Problems

Stability of the value function and solution mapping of parametric optimization problems under
variational convergence of the objective function and feasible mapping, together with the
extended-real variant of Berge's maximum theorem and semicontinuity equivalences.

## Main declarations

- `Papers.arxiv_2608_25789.prop_main0_a`, `Papers.arxiv_2608_25789.prop_main0_b`:
  lower hypo- and epi-limit stability of value functions.
- `Papers.arxiv_2608_25789.prop_main1`: upper hypo-limit stability of value functions.
- `Papers.arxiv_2608_25789.theorem_MT0_a`, `Papers.arxiv_2608_25789.theorem_MT0_b`,
  `Papers.arxiv_2608_25789.theorem_MT0_c`: stability under continuous convergence of both
  objective functions and feasible mappings.
- `upperHemicontinuous_and_isCompactValued_iff_isOsc_and_isLocallyBoundedMap`,
  `Papers.arxiv_2608_25789.lowerHemicontinuous_iff_isIsc`,
  `Papers.arxiv_2608_25789.TendstoContMap.isIsc`,
  `Papers.arxiv_2608_25789.TendstoContMap.isContinuousMap`,
  `isNonemptyValued_of_isProperMap_of_isContinuousMap_of_isLocallyBoundedMap`:
  hemicontinuity vs. sequential outer/inner semicontinuity equivalences, continuity of continuous
  multifunction limits, and clopen-domain nonempty-valuedness on preconnected parameter spaces.
- `Papers.arxiv_2608_25789.cor_berge_variant_a`,
  `Papers.arxiv_2608_25789.cor_berge_variant_b`,
  `Papers.arxiv_2608_25789.cor_berge_variant_c`: generalized Berge's maximum theorem for proper
  feasible mappings and extended-real objective functions.
- `Papers.arxiv_2608_25789.theorem_MT1_a`, `Papers.arxiv_2608_25789.theorem_MT1_b`,
  `Papers.arxiv_2608_25789.cor_stability_c_g`: stability under continuous convergence of
  objective functions and graphical convergence of feasible mappings.

## Source correspondence

- `ArXiv.tex`, Section 3 (lines 615–906):
  - Proposition 3.1 (`\label{prop:main0}`, lines 621–637): `prop_main0_a`, `prop_main0_b`.
  - Proposition 3.2 (`\label{prop:main1}`, lines 659–668): `prop_main1`.
  - Theorem 3.1 (`\label{MT0}`, lines 672–691): `theorem_MT0_a`, `theorem_MT0_b`, `theorem_MT0_c`.
  - Corollary 3.1 (`\label{cor:berge-variant}`, lines 844–853) and Remark 3.3 (lines 855–866),
    with Remark 2.5 (`\label{rem:continuous2}`, line 439) continuous-limit continuity:
    `upperHemicontinuous_and_isCompactValued_iff_isOsc_and_isLocallyBoundedMap`,
    `lowerHemicontinuous_iff_isIsc`, `TendstoContMap.isIsc`, `TendstoContMap.isContinuousMap`,
    `isNonemptyValued_of_isProperMap_of_isContinuousMap_of_isLocallyBoundedMap`,
    `cor_berge_variant_a`, `cor_berge_variant_b`, `cor_berge_variant_c`.
  - Theorem 3.2 (`\label{MT1}`, lines 871–894): `theorem_MT1_a`, `theorem_MT1_b`.
  - Corollary 3.2 (`\label{cor:stability-c-g}`, lines 898–906): `cor_stability_c_g`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set TopologicalSpace Topology

namespace Papers.arxiv_2608_25789

/-! ### Value Function Lower and Upper Limit Propositions -/

/-- Lower hypo-limit inequality $v \le h\text{-}\liminf_k v^k$ for the parametric value function
when $u \le e\text{-}\liminf_k u^k$, $\Phi \subseteq g\text{-}\liminf_k \Phi^k$, $\Phi$ is
compact-valued, and $u(\cdot, y)$ is upper semicontinuous for every $y$. -/
theorem prop_main0_a {X Y : Type*}
    [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [FirstCountableTopology Y]
    {uk : ℕ → X → Y → EReal} {u : X → Y → EReal}
    {Φk : ℕ → Y → Set X} {Φ : Y → Set X}
    (hu : (fun p : X × Y ↦ u p.1 p.2) ≤ eLiminf (fun k p ↦ uk k p.1 p.2))
    (hΦ : ∀ y : Y, Φ y ⊆ gLiminf Φk y)
    (hcomp : IsCompactValued Φ)
    (husc : ∀ y : Y, UpperSemicontinuous (fun x ↦ u x y)) :
    valueFn u Φ ≤ hLiminf (fun k ↦ valueFn (uk k) (Φk k)) := by
  rw [le_hLiminf_iff]
  intro y
  rcases (Φ y).eq_empty_or_nonempty with hemp | hne
  · refine ⟨fun _ ↦ y, tendsto_const_nhds, ?_⟩
    rw [valueFn_of_eq_empty hemp]
    exact bot_le
  · obtain ⟨x, hxS⟩ := exists_mem_solMap_of_isCompact_of_usc (hcomp y) hne (husc y)
    have hxΦ : x ∈ Φ y := hxS.1
    have hval : valueFn u Φ y = u x y := hxS.2.symm
    obtain ⟨yk, xk, hyk, hxk, hev⟩ := mem_gLiminf_iff_exists_seq.mp (hΦ y hxΦ)
    refine ⟨yk, hyk, ?_⟩
    have hu_le : u x y ≤ liminf (fun k ↦ uk k (xk k) (yk k)) atTop :=
      le_eLiminf_iff.mp hu (x, y) (fun k ↦ (xk k, yk k)) (hxk.prodMk_nhds hyk)
    have hev_le : ∀ᶠ k in atTop, uk k (xk k) (yk k) ≤ valueFn (uk k) (Φk k) (yk k) :=
      hev.mono fun k hk ↦ le_valueFn hk
    have hlim_le : liminf (fun k ↦ uk k (xk k) (yk k)) atTop ≤
        liminf (fun k ↦ valueFn (uk k) (Φk k) (yk k)) atTop :=
      liminf_le_liminf hev_le (by isBoundedDefault) (by isBoundedDefault)
    rw [hval]
    exact hu_le.trans hlim_le

/-- Lower epi-limit inequality $v \le e\text{-}\liminf_k v^k$ for the parametric value function
when $u \le e\text{-}\liminf_k u^k$ and $\Phi \subseteq c\text{-}\liminf_k \Phi^k$. -/
theorem prop_main0_b {X Y : Type*}
    [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [FirstCountableTopology Y]
    {uk : ℕ → X → Y → EReal} {u : X → Y → EReal}
    {Φk : ℕ → Y → Set X} {Φ : Y → Set X}
    (hu : (fun p : X × Y ↦ u p.1 p.2) ≤ eLiminf (fun k p ↦ uk k p.1 p.2))
    (hΦ : ∀ y : Y, Φ y ⊆ cLiminf Φk y) :
    valueFn u Φ ≤ eLiminf (fun k ↦ valueFn (uk k) (Φk k)) := by
  rw [le_eLiminf_iff]
  intro y yk hyk
  rcases (Φ y).eq_empty_or_nonempty with hemp | _
  · rw [valueFn_of_eq_empty hemp]
    exact bot_le
  · refine iSup₂_le fun x hxΦ ↦ ?_
    obtain ⟨xk, hxk, hev⟩ :=
      TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp (hΦ y hxΦ yk hyk)
    have hu_le : u x y ≤ liminf (fun k ↦ uk k (xk k) (yk k)) atTop :=
      le_eLiminf_iff.mp hu (x, y) (fun k ↦ (xk k, yk k)) (hxk.prodMk_nhds hyk)
    have hev_le : ∀ᶠ k in atTop, uk k (xk k) (yk k) ≤ valueFn (uk k) (Φk k) (yk k) :=
      hev.mono fun k hk ↦ le_valueFn hk
    have hlim_le : liminf (fun k ↦ uk k (xk k) (yk k)) atTop ≤
        liminf (fun k ↦ valueFn (uk k) (Φk k) (yk k)) atTop :=
      liminf_le_liminf hev_le (by isBoundedDefault) (by isBoundedDefault)
    exact hu_le.trans hlim_le

/-- Upper hypo-limit inequality $h\text{-}\limsup_k v^k \le v$ for the parametric value function
when $h\text{-}\limsup_k u^k \le u$, $g\text{-}\limsup_k \Phi^k \subseteq \Phi$, and $\{\Phi^k\}$
is eventually locally bounded into a proper metric space. -/
theorem prop_main1 {X Y : Type*}
    [MetricSpace X] [ProperSpace X]
    [TopologicalSpace Y] [FirstCountableTopology Y]
    {uk : ℕ → X → Y → EReal} {u : X → Y → EReal}
    {Φk : ℕ → Y → Set X} {Φ : Y → Set X}
    (hu : hLimsup (fun k p ↦ uk k p.1 p.2) ≤ fun p : X × Y ↦ u p.1 p.2)
    (hΦ : ∀ y : Y, gLimsup Φk y ⊆ Φ y)
    (helb : IsElb Φk) :
    hLimsup (fun k ↦ valueFn (uk k) (Φk k)) ≤ valueFn u Φ := by
  rw [hLimsup_le_iff]
  intro y yk hyk
  by_contra hnot
  push Not at hnot
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hnot
  have hfreq : ∃ᶠ k in atTop, (r : EReal) < valueFn (uk k) (Φk k) (yk k) :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) hr2
  have hstep : ∀ (m : ℕ), ∃ k > m, (r : EReal) < valueFn (uk k) (Φk k) (yk k) := fun m ↦ by
    obtain ⟨k, hk, hlt⟩ := frequently_atTop.mp hfreq (m + 1)
    exact ⟨k, Nat.lt_of_succ_le hk, hlt⟩
  have h0 : ∃ k, (r : EReal) < valueFn (uk k) (Φk k) (yk k) := by
    obtain ⟨k, -, hlt⟩ := frequently_atTop.mp hfreq 0
    exact ⟨k, hlt⟩
  let φ : ℕ → ℕ := Nat.rec h0.choose fun _ prev ↦ (hstep prev).choose
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦ (hstep (φ j)).choose_spec.1
  have hφ_gt : ∀ j : ℕ, (r : EReal) < valueFn (uk (φ j)) (Φk (φ j)) (yk (φ j)) := fun j ↦ by
    cases j with
    | zero => exact h0.choose_spec
    | succ m => exact (hstep (φ m)).choose_spec.2
  have hchoice : ∀ j : ℕ, ∃ x ∈ Φk (φ j) (yk (φ j)), (r : EReal) < uk (φ j) x (yk (φ j)) :=
    fun j ↦ by
      have hlt := hφ_gt j
      by_contra hnone
      push Not at hnone
      have hle : valueFn (uk (φ j)) (Φk (φ j)) (yk (φ j)) ≤ (r : EReal) :=
        iSup₂_le fun x hx ↦ hnone x hx
      exact not_lt_of_ge hle hlt
  choose xj hxj_mem hxj_gt using hchoice
  obtain ⟨N₀, hB⟩ := helb y yk hyk
  have hxj_ball : ∀ᶠ j in atTop, xj j ∈ ⋃ k ≥ N₀, Φk k (yk k) :=
    eventually_atTop.mpr ⟨N₀, fun j hj ↦
      mem_iUnion₂.mpr ⟨φ j, hj.trans (hφ.id_le j), hxj_mem j⟩⟩
  obtain ⟨R, hR⟩ := hB.subset_closedBall (xj 0)
  have hcomp : IsCompact (Metric.closedBall (xj 0) R) := isCompact_closedBall (xj 0) R
  have hseq_sub : ∃ᶠ j in atTop, xj j ∈ Metric.closedBall (xj 0) R :=
    (hxj_ball.mono fun j hj ↦ hR hj).frequently
  obtain ⟨xtilde, _, ψ, hψ, hx_tendsto⟩ := hcomp.tendsto_subseq' hseq_sub
  have hφψ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hxtilde_mem : xtilde ∈ Φ y := hΦ y (mem_gLimsup_iff_exists_subseq.mpr
    ⟨φ ∘ ψ, fun m ↦ yk (φ (ψ m)), fun m ↦ xj (ψ m), hφψ,
      hyk.comp hφψ.tendsto_atTop, hx_tendsto, fun m ↦ hxj_mem (ψ m)⟩)
  have hu_le : limsup (fun m ↦ uk (φ (ψ m)) (xj (ψ m)) (yk (φ (ψ m)))) atTop ≤ u xtilde y :=
    (hLimsup_le_iff_subseq (f := fun k (p : X × Y) ↦ uk k p.1 p.2)
      (g := fun p : X × Y ↦ u p.1 p.2)).mp (hu (xtilde, y)) (φ ∘ ψ)
      (fun m ↦ (xj (ψ m), yk (φ (ψ m)))) hφψ
      (hx_tendsto.prodMk_nhds (hyk.comp hφψ.tendsto_atTop))
  have hr_le : (r : EReal) ≤ limsup (fun m ↦ uk (φ (ψ m)) (xj (ψ m)) (yk (φ (ψ m)))) atTop :=
    le_limsup_of_le (by isBoundedDefault) fun b hb ↦ by
      obtain ⟨m, hm⟩ := eventually_atTop.mp hb
      exact (hxj_gt (ψ m)).le.trans (hm m le_rfl)
  have hv_le : valueFn u Φ y < (r : EReal) := hr1
  have hr_le_v : (r : EReal) ≤ valueFn u Φ y :=
    (hr_le.trans hu_le).trans (le_valueFn hxtilde_mem)
  exact not_lt_of_ge hr_le_v hv_le

/-! ### Main Stability Theorems and Generalized Berge Maximum Theorem -/

/-- Outer graphical limit inclusion $g\text{-}\limsup_k S^k \subseteq S$ of approximate solution
mappings under continuous convergence $u^k \xrightarrow{c} u$ and $\Phi^k \xrightarrow{c} \Phi$. -/
theorem theorem_MT0_a {X Y : Type*}
    [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [FirstCountableTopology Y]
    {uk : ℕ → X → Y → EReal} {u : X → Y → EReal}
    {Φk : ℕ → Y → Set X} {Φ : Y → Set X}
    (hu : TendstoCont (fun k (p : X × Y) ↦ uk k p.1 p.2) (fun p : X × Y ↦ u p.1 p.2))
    (hΦ : TendstoContMap Φk Φ) :
    ∀ y : Y, gLimsup (fun k ↦ solMap (uk k) (Φk k)) y ⊆ solMap u Φ y := by
  intro y x hx
  obtain ⟨φ, yk, xk, hφ, hyk, hxk, hmem⟩ := mem_gLimsup_iff_exists_subseq.mp hx
  have hxΦk : ∀ j : ℕ, xk j ∈ Φk (φ j) (yk j) := fun j ↦ (hmem j).1
  have hvalk : ∀ j : ℕ, valueFn (uk (φ j)) (Φk (φ j)) (yk j) = uk (φ j) (xk j) (yk j) :=
    fun j ↦ (hmem j).2.symm
  have hxΦ : x ∈ Φ y :=
    (tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset.mp hΦ).2 y
      (mem_gLimsup_iff_exists_subseq.mpr ⟨φ, yk, xk, hφ, hyk, hxk, hxΦk⟩)
  have hu_e : (fun p : X × Y ↦ u p.1 p.2) ≤ eLiminf (fun k p ↦ uk k p.1 p.2) :=
    (tendstoCont_iff_hLimsup_le_and_le_eLiminf.mp hu).2
  have hΦ_c : ∀ y' : Y, Φ y' ⊆ cLiminf Φk y' :=
    (tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset.mp hΦ).1
  have hv_e : valueFn u Φ ≤ eLiminf (fun k ↦ valueFn (uk k) (Φk k)) :=
    prop_main0_b hu_e hΦ_c
  have hv_le : valueFn u Φ y ≤ liminf (fun j ↦ valueFn (uk (φ j)) (Φk (φ j)) (yk j)) atTop :=
    le_eLiminf_iff_subseq.mp hv_e y φ yk hφ hyk
  have hu_sub : Tendsto (fun j ↦ uk (φ j) (xk j) (yk j)) atTop (𝓝 (u x y)) :=
    prop_c_convergence_subseq.mp hu (x, y) φ (fun j ↦ (xk j, yk j)) hφ (hxk.prodMk_nhds hyk)
  have hlim_eq : liminf (fun j ↦ valueFn (uk (φ j)) (Φk (φ j)) (yk j)) atTop = u x y := by
    have hfun : (fun j ↦ valueFn (uk (φ j)) (Φk (φ j)) (yk j)) =
        fun j ↦ uk (φ j) (xk j) (yk j) := funext hvalk
    rw [hfun]
    exact hu_sub.liminf_eq
  rw [hlim_eq] at hv_le
  exact ⟨hxΦ, le_antisymm (le_valueFn hxΦ) hv_le⟩

/-- Continuous convergence $v^k \xrightarrow{c} v$ of approximate value functions and eventual
local boundedness of $\{S^k\}$ under $u^k \xrightarrow{c} u$, $\Phi^k \xrightarrow{c} \Phi$, and
eventual local boundedness of $\{\Phi^k\}$. -/
theorem theorem_MT0_b {X Y : Type*}
    [MetricSpace X] [ProperSpace X]
    [TopologicalSpace Y] [FirstCountableTopology Y]
    {uk : ℕ → X → Y → EReal} {u : X → Y → EReal}
    {Φk : ℕ → Y → Set X} {Φ : Y → Set X}
    (hu : TendstoCont (fun k (p : X × Y) ↦ uk k p.1 p.2) (fun p : X × Y ↦ u p.1 p.2))
    (hΦ : TendstoContMap Φk Φ)
    (helb : IsElb Φk) :
    TendstoCont (fun k ↦ valueFn (uk k) (Φk k)) (valueFn u Φ) ∧
      IsElb (fun k ↦ solMap (uk k) (Φk k)) := by
  have hcont_u := tendstoCont_iff_hLimsup_le_and_le_eLiminf.mp hu
  have hcont_Φ := tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset.mp hΦ
  have h_e : valueFn u Φ ≤ eLiminf (fun k ↦ valueFn (uk k) (Φk k)) :=
    prop_main0_b hcont_u.2 hcont_Φ.1
  have h_h : hLimsup (fun k ↦ valueFn (uk k) (Φk k)) ≤ valueFn u Φ :=
    prop_main1 hcont_u.1 hcont_Φ.2 helb
  exact ⟨tendstoCont_iff_hLimsup_le_and_le_eLiminf.mpr ⟨h_h, h_e⟩,
    (prop_elb_cont1.1 helb)⟩

/-- Strong eventual local boundedness of $\{S^k\}$, nonempty-bounded-valuedness of
$g\text{-}\limsup_k S^k$, and nonempty-valuedness of $S$ under $u^k \xrightarrow{c} u$,
$\Phi^k \xrightarrow{c} \Phi$, strong eventual local boundedness of $\{\Phi^k\}$, closed fibers of
$\Phi^k$, and upper semicontinuity of $u^k(\cdot, y)$. -/
theorem theorem_MT0_c {X Y : Type*}
    [MetricSpace X] [ProperSpace X]
    [TopologicalSpace Y] [FirstCountableTopology Y]
    {uk : ℕ → X → Y → EReal} {u : X → Y → EReal}
    {Φk : ℕ → Y → Set X} {Φ : Y → Set X}
    (hu : TendstoCont (fun k (p : X × Y) ↦ uk k p.1 p.2) (fun p : X × Y ↦ u p.1 p.2))
    (hΦ : TendstoContMap Φk Φ)
    (hselb : IsSelb Φk)
    (hclosed : ∀ k : ℕ, IsClosedValued (Φk k))
    (husc : ∀ k : ℕ, ∀ y : Y, UpperSemicontinuous (fun x ↦ uk k x y)) :
    IsSelb (fun k ↦ solMap (uk k) (Φk k)) ∧
      (∀ y : Y, (gLimsup (fun k ↦ solMap (uk k) (Φk k)) y).Nonempty ∧
        Bornology.IsBounded (gLimsup (fun k ↦ solMap (uk k) (Φk k)) y)) ∧
      IsNonemptyValued (solMap u Φ) := by
  have hselb_S : IsSelb (fun k ↦ solMap (uk k) (Φk k)) :=
    prop_elb_cont1.2.2 hselb hclosed husc
  have hsup_S : ∀ y : Y, gLimsup (fun k ↦ solMap (uk k) (Φk k)) y ⊆ solMap u Φ y :=
    theorem_MT0_a hu hΦ
  have hne_bdd : ∀ y : Y, (gLimsup (fun k ↦ solMap (uk k) (Φk k)) y).Nonempty ∧
      Bornology.IsBounded (gLimsup (fun k ↦ solMap (uk k) (Φk k)) y) := fun y ↦ by
    have hcomp := (prop_elb_cont (Ψ := solMap u Φ)).2.1 hselb_S y (fun _ ↦ y) tendsto_const_nhds
    obtain ⟨x, hx⟩ := hcomp.1
    have hne : (gLimsup (fun k ↦ solMap (uk k) (Φk k)) y).Nonempty :=
      ⟨x, seqSetLimsup_subset_gLimsup (fun k ↦ solMap (uk k) (Φk k)) tendsto_const_nhds hx⟩
    have hbdd_S_y : Bornology.IsBounded (gLimsup (fun k ↦ solMap (uk k) (Φk k)) y) := by
      have hcont_Φ := tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset.mp hΦ
      have helb_Φ : IsElb Φk := hselb.isElb
      obtain ⟨V, hV, hbddV⟩ := prop_elb_cont.1 helb_Φ hcont_Φ.1 y
      have hsub_Φ : gLimsup (fun k ↦ solMap (uk k) (Φk k)) y ⊆ Φ y := fun z hz ↦
        (hsup_S y hz).1
      exact hbddV.subset (hsub_Φ.trans (subset_biUnion_of_mem (mem_of_mem_nhds hV)))
    exact ⟨hne, hbdd_S_y⟩
  have hne_S : IsNonemptyValued (solMap u Φ) := fun y ↦ by
    obtain ⟨x, hx⟩ := (hne_bdd y).1
    exact ⟨x, hsup_S y hx⟩
  exact ⟨hselb_S, hne_bdd, hne_S⟩

/-- On a first-countable parameter space and a proper metric target space, a multifunction is
upper hemicontinuous and compact-valued if and only if it is outer semicontinuous and locally
bounded. -/
theorem upperHemicontinuous_and_isCompactValued_iff_isOsc_and_isLocallyBoundedMap
    {X Y : Type*} [MetricSpace X] [ProperSpace X]
    [TopologicalSpace Y] [FirstCountableTopology Y] {Φ : Y → Set X} :
    UpperHemicontinuous Φ ∧ IsCompactValued Φ ↔ IsOsc Φ ∧ IsLocallyBoundedMap Φ := by
  refine ⟨fun ⟨huhc, hcomp⟩ ↦ ⟨?_, ?_⟩, fun ⟨hosc, hlb⟩ ↦ ⟨?_, ?_⟩⟩
  · intro y yk hyk x hx
    obtain ⟨φ, xj, hφ, hxj, hmem⟩ :=
      TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hx
    exact UpperHemicontinuousAt.mem_of_tendsto (huhc y) (hcomp y).isClosed
      (hyk.comp hφ.tendsto_atTop) (Eventually.of_forall hmem).frequently hxj
  · intro y
    rcases (univ : Set X).eq_empty_or_nonempty with hemp | ⟨x₀, _⟩
    · refine ⟨univ, univ_mem, Bornology.isBounded_empty.subset fun x _ ↦ ?_⟩
      exfalso; exact hemp.subset (mem_univ x)
    obtain ⟨R, hR⟩ := (hcomp y).isBounded.subset_closedBall x₀
    let U : Set X := Metric.ball x₀ (max R 0 + 1)
    have hΦU : Φ y ⊆ U := hR.trans (Metric.closedBall_subset_ball
      (lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)))
    have hev : ∀ᶠ z in 𝓝 y, Φ z ⊆ U :=
      upperHemicontinuous_iff_forall_isOpen.mp huhc y U Metric.isOpen_ball hΦU
    exact ⟨{z | Φ z ⊆ U}, hev,
      Metric.isBounded_ball.subset (iUnion₂_subset fun _ hz ↦ hz)⟩
  · rw [upperHemicontinuous_iff]
    intro y₀
    obtain ⟨V, hV, hB⟩ := hlb y₀
    let K : Set X := closure (⋃ z ∈ V, Φ z)
    have hK_comp : IsCompact K :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hB.closure
    have hevK : ∀ᶠ y in 𝓝 y₀, Φ y ⊆ K :=
      Filter.mem_of_superset hV fun y hy x hx ↦
        subset_closure (mem_iUnion₂.mpr ⟨y, hy, hx⟩)
    refine UpperHemicontinuousAt.of_sequences hK_comp.isSeqCompact hevK
      fun yk hyk xk hxk_mem x₀ hxk_lim ↦ hosc y₀ yk hyk ?_
    exact TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr
      ⟨id, xk, strictMono_id, hxk_lim, hxk_mem⟩
  · intro y
    have hcl_sub : closure (Φ y) ⊆ Φ y := by
      rw [← TopologicalSpace.seqSetLimsup_const]
      exact hosc y (fun _ ↦ y) tendsto_const_nhds
    have hclosed : IsClosed (Φ y) := isClosed_of_closure_subset hcl_sub
    obtain ⟨V, hV, hB⟩ := hlb y
    have hbdd : Bornology.IsBounded (Φ y) :=
      hB.subset fun x hx ↦ mem_iUnion₂.mpr ⟨y, mem_of_mem_nhds hV, hx⟩
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- On first-countable spaces, a multifunction is lower hemicontinuous if and only if it is inner
semicontinuous. -/
theorem lowerHemicontinuous_iff_isIsc {X Y : Type*}
    [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [FirstCountableTopology Y] {Φ : Y → Set X} :
    LowerHemicontinuous Φ ↔ IsIsc Φ := by
  refine ⟨fun hlhc y yk hyk x hx ↦ ?_, fun hisc ↦ ?_⟩
  · obtain ⟨xk, hxk_ev, hxk_lim⟩ :=
      LowerHemicontinuousAt.exists_seq_tendsto (hlhc y) hyk hx
    exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr ⟨xk, hxk_lim, hxk_ev⟩
  · rw [lowerHemicontinuous_iff]
    intro y
    rw [lowerHemicontinuousAt_iff]
    intro U hU ⟨x₀, hx₀Φ, hx₀U⟩
    by_contra hc
    rw [Filter.not_eventually] at hc
    obtain ⟨yk, hyk, hykU⟩ := exists_seq_forall_of_frequently hc
    obtain ⟨xk, hxk_lim, hxk_ev⟩ :=
      TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp (hisc y yk hyk hx₀Φ)
    obtain ⟨n, hnx, hnU⟩ := (hxk_ev.and (hxk_lim.eventually (hU.mem_nhds hx₀U))).exists
    exact hykU n ⟨xk n, hnx, hnU⟩

/-- Under continuous convergence $\Phi^k \xrightarrow{c} \Psi$ into a proper metric space, the
limit multifunction $\Psi$ is inner semicontinuous. -/
theorem TendstoContMap.isIsc {Y X : Type*} [TopologicalSpace Y] [MetricSpace X] [ProperSpace X]
    {Φ : ℕ → Y → Set X} {Ψ : Y → Set X} (h : TendstoContMap Φ Ψ) :
    IsIsc Ψ := by
  intro y yk hyk x hx
  by_contra hnot
  rw [TopologicalSpace.mem_seqSetLiminf_iff] at hnot
  push Not at hnot
  obtain ⟨U, hU, hfreq⟩ := hnot
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := r / 2
  have hε : 0 < ε := half_pos hr
  have hball_sub : Metric.closedBall x ε ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU
  have hstep : ∀ n : ℕ, ∃ k ≥ n, Metric.closedBall x ε ∩ Ψ (yk k) = ∅ := fun n ↦ by
    obtain ⟨k, hk, hk_emp⟩ := frequently_atTop.mp hfreq n
    refine ⟨k, hk, eq_empty_iff_forall_notMem.mpr fun z ⟨hz1, hz2⟩ ↦ ?_⟩
    exact eq_empty_iff_forall_notMem.mp hk_emp z ⟨hball_sub hz1, hz2⟩
  let φ : ℕ → ℕ := Nat.rec (hstep 0).choose fun _ prev ↦ (hstep (prev + 1)).choose
  have hφ : StrictMono φ :=
    strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_succ_le (hstep (φ m + 1)).choose_spec.1
  have hdisj : ∀ m : ℕ, Metric.closedBall x ε ∩ Ψ (yk (φ m)) = ∅ := fun m ↦ by
    cases m with
    | zero => exact (hstep 0).choose_spec.2
    | succ k => exact (hstep (φ k + 1)).choose_spec.2
  have htail_disj : ∀ m : ℕ, ∃ K : ℕ, ∀ k ≥ K, Φ k (yk (φ m)) ∩ Metric.closedBall x ε = ∅ := by
    intro m
    by_contra hnot_k
    push Not at hnot_k
    let α : ℕ → ℕ := Nat.rec (hnot_k 0).choose fun _ prev ↦ (hnot_k (prev + 1)).choose
    have hα : StrictMono α :=
      strictMono_nat_of_lt_succ fun j ↦ Nat.lt_of_succ_le (hnot_k (α j + 1)).choose_spec.1
    have hz_ex : ∀ j : ℕ, (Φ (α j) (yk (φ m)) ∩ Metric.closedBall x ε).Nonempty := fun j ↦ by
      cases j with
      | zero => exact (hnot_k 0).choose_spec.2
      | succ i => exact (hnot_k (α i + 1)).choose_spec.2
    choose z hz1 hz2 using hz_ex
    obtain ⟨z₀, hz₀_ball, β, hβ, hz₀_lim⟩ := (isCompact_closedBall x ε).tendsto_subseq hz2
    have hz₀_sup : z₀ ∈ TopologicalSpace.seqSetLimsup (fun k ↦ Φ k (yk (φ m))) :=
      TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr
        ⟨α ∘ β, z ∘ β, hα.comp hβ, hz₀_lim, fun j ↦ hz1 (β j)⟩
    have hz₀_Ψ : z₀ ∈ Ψ (yk (φ m)) := by
      rw [← (h (yk (φ m)) (fun _ ↦ yk (φ m)) tendsto_const_nhds).1]
      exact hz₀_sup
    have hz₀_in : z₀ ∈ Metric.closedBall x ε ∩ Ψ (yk (φ m)) := ⟨hz₀_ball, hz₀_Ψ⟩
    rw [hdisj m] at hz₀_in
    exact hz₀_in
  choose K hK using htail_disj
  let ψ : ℕ → ℕ := Nat.rec (K 0) fun m prev ↦ max (prev + 1) (K (m + 1))
  have hψ : StrictMono ψ :=
    strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_succ_le (le_max_left _ _)
  have hK_le : ∀ m : ℕ, K m ≤ ψ m := fun m ↦ by
    cases m <;> [exact le_rfl; exact le_max_right _ _]
  obtain ⟨zk, hzk, hzk_sub⟩ := extend_subseq_tendsto hψ (hyk.comp hφ.tendsto_atTop)
  have hx_liminf : x ∈ TopologicalSpace.seqSetLiminf (fun k ↦ Φ k (zk k)) := by
    rw [(h y zk hzk).2]
    exact hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (TopologicalSpace.mem_seqSetLiminf_iff.mp hx_liminf (Metric.ball x ε)
      (Metric.ball_mem_nhds x hε))
  obtain ⟨w, hw_ball, hw_Φ⟩ := hN (ψ N) (hψ.id_le N)
  rw [hzk_sub N] at hw_Φ
  have hw_in : w ∈ Φ (ψ N) (yk (φ N)) ∩ Metric.closedBall x ε :=
    ⟨hw_Φ, Metric.ball_subset_closedBall hw_ball⟩
  rw [hK N (ψ N) (hK_le N)] at hw_in
  exact hw_in

/-- Under continuous convergence $\Phi^k \xrightarrow{c} \Psi$ on a first-countable parameter space
and proper metric target space, the limit multifunction $\Psi$ is continuous (both outer and inner
semicontinuous). -/
theorem TendstoContMap.isContinuousMap {Y X : Type*}
    [TopologicalSpace Y] [FirstCountableTopology Y] [MetricSpace X] [ProperSpace X]
    {Φ : ℕ → Y → Set X} {Ψ : Y → Set X} (h : TendstoContMap Φ Ψ) :
    IsContinuousMap Ψ :=
  ⟨h.isOsc, h.isIsc⟩

/-- On a preconnected first-countable parameter space and a proper metric target space, every
proper, continuous, locally bounded multifunction has clopen nonempty domain and is therefore
nonempty-valued everywhere. -/
theorem isNonemptyValued_of_isProperMap_of_isContinuousMap_of_isLocallyBoundedMap
    {X Y : Type*} [MetricSpace X] [ProperSpace X]
    [TopologicalSpace Y] [FirstCountableTopology Y] [PreconnectedSpace Y] {Φ : Y → Set X}
    (hprop : IsProperMap Φ) (hcont : IsContinuousMap Φ) (hlb : IsLocallyBoundedMap Φ) :
    IsNonemptyValued Φ := by
  have huhc : UpperHemicontinuous Φ :=
    (upperHemicontinuous_and_isCompactValued_iff_isOsc_and_isLocallyBoundedMap.mpr
      ⟨hcont.1, hlb⟩).1
  have hlhc : LowerHemicontinuous Φ := lowerHemicontinuous_iff_isIsc.mpr hcont.2
  have hclosed : IsClosed (domMap Φ) := huhc.isClosed_domain
  have hopen : IsOpen (domMap Φ) := by
    simpa [domMap_def] using
      lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hlhc univ isOpen_univ
  have heq : domMap Φ = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ hprop
  exact fun y ↦ mem_domMap_iff.mp (heq.symm ▸ mem_univ y)

/-- Lower semicontinuity of the extended-real value function when the objective function is lower
semicontinuous and the feasible mapping is inner semicontinuous (without requiring
nonempty-valuedness). -/
theorem cor_berge_variant_a {X Y : Type*}
    [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [FirstCountableTopology Y]
    {u : X → Y → EReal} {Φ : Y → Set X} :
    LowerSemicontinuous (fun p : X × Y ↦ u p.1 p.2) →
      IsIsc Φ →
      LowerSemicontinuous (valueFn u Φ) :=
  fun hu hisc ↦ lowerSemicontinuous_valueFn hu (lowerHemicontinuous_iff_isIsc.mpr hisc)

/-- Upper semicontinuity of the extended-real value function when the objective function is upper
semicontinuous and the feasible mapping is outer semicontinuous and locally bounded (without
requiring nonempty-valuedness). -/
theorem cor_berge_variant_b {X Y : Type*}
    [MetricSpace X] [ProperSpace X]
    [TopologicalSpace Y] [FirstCountableTopology Y]
    {u : X → Y → EReal} {Φ : Y → Set X} :
    UpperSemicontinuous (fun p : X × Y ↦ u p.1 p.2) →
      IsOsc Φ →
      IsLocallyBoundedMap Φ →
      UpperSemicontinuous (valueFn u Φ) := by
  intro hu hosc hlb
  have hu_h : hLimsup (fun _ p ↦ u p.1 p.2) ≤ fun p : X × Y ↦ u p.1 p.2 := by
    rw [hLimsup_le_iff]
    intro p pk hpk
    exact (hpk.limsup_comp_le_limsup (u := fun q : X × Y ↦ u q.1 q.2)).trans (hu.limsup_le p)
  have hv_h : hLimsup (fun _ ↦ valueFn u Φ) ≤ valueFn u Φ :=
    prop_main1 hu_h (isOsc_iff_gLimsup_const.mp hosc)
      (isElb_const_iff_isLocallyBoundedMap.mpr hlb)
  intro y r hr
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨yk, hyk_t, hny⟩ := exists_seq_forall_of_frequently hnot
  have hle : limsup (fun k ↦ valueFn u Φ (yk k)) atTop ≤ valueFn u Φ y :=
    hLimsup_le_iff.mp hv_h y yk hyk_t
  have hr_le : r ≤ limsup (fun k ↦ valueFn u Φ (yk k)) atTop :=
    le_limsup_of_le (by isBoundedDefault) fun b hb ↦ by
      obtain ⟨k, hk⟩ := eventually_atTop.mp hb
      exact (not_lt.mp (hny k)).trans (hk k le_rfl)
  exact not_lt_of_ge (hr_le.trans hle) hr

/-- Extended-real variant of Berge's maximum theorem on a preconnected first-countable parameter
space and proper metric target space: for a proper, continuous, locally bounded feasible mapping
and a continuous extended-real objective function, the value function is continuous and the
solution mapping is nonempty-valued, locally bounded, and outer semicontinuous. -/
theorem cor_berge_variant_c {X Y : Type*}
    [MetricSpace X] [ProperSpace X]
    [TopologicalSpace Y] [FirstCountableTopology Y] [PreconnectedSpace Y]
    {u : X → Y → EReal} {Φ : Y → Set X} :
    IsProperMap Φ →
      Continuous (fun p : X × Y ↦ u p.1 p.2) →
      IsContinuousMap Φ →
      IsLocallyBoundedMap Φ →
      Continuous (valueFn u Φ) ∧
        IsNonemptyValued (solMap u Φ) ∧
        IsLocallyBoundedMap (solMap u Φ) ∧
        IsOsc (solMap u Φ) := by
  intro hprop hu hΦ hlb
  have hne : IsNonemptyValued Φ :=
    isNonemptyValued_of_isProperMap_of_isContinuousMap_of_isLocallyBoundedMap hprop hΦ hlb
  have hu_c : TendstoCont (fun _ (p : X × Y) ↦ u p.1 p.2) (fun p : X × Y ↦ u p.1 p.2) :=
    fun p pk hpk ↦ hu.continuousAt.tendsto.comp hpk
  have hΦ_c : TendstoContMap (fun _ : ℕ ↦ Φ) Φ :=
    isContinuousMap_iff_tendstoContMap_const.mp hΦ
  have helb : IsElb (fun _ : ℕ ↦ Φ) :=
    isElb_const_iff_isLocallyBoundedMap.mpr hlb
  have hmt := theorem_MT0_b hu_c hΦ_c helb
  have hv_cont : Continuous (valueFn u Φ) := hmt.1.continuous
  have hS_lb : IsLocallyBoundedMap (solMap u Φ) :=
    isElb_const_iff_isLocallyBoundedMap.mp hmt.2
  have hS_osc : IsOsc (solMap u Φ) :=
    isOsc_iff_gLimsup_const.mpr (theorem_MT0_a hu_c hΦ_c)
  have hclosed : IsClosedValued Φ := isClosedValued_of_isClosedGraph hΦ_c.isClosedGraph
  have hselb : IsSelb (fun _ : ℕ ↦ Φ) := helb.isSelb_of_isEnv ⟨0, fun _ _ ↦ hne⟩
  have husc : ∀ _ : ℕ, ∀ y : Y, UpperSemicontinuous (fun x ↦ u x y) := fun _ y ↦
    hu.upperSemicontinuous.comp (Continuous.prodMk_left y)
  have hS_ne : IsNonemptyValued (solMap u Φ) :=
    (theorem_MT0_c hu_c hΦ_c hselb (fun _ ↦ hclosed) husc).2.2
  exact ⟨hv_cont, hS_ne, hS_lb, hS_osc⟩

/-- Eventual uniform boundedness of $\{S^k\}$ and uniform boundedness and compact-valuedness of $S$
under $u^k \xrightarrow{c} u$, $\Phi^k \xrightarrow{g} \Phi$, and eventual uniform boundedness of
$\{\Phi^k\}$. -/
theorem theorem_MT1_a {X Y : Type*}
    [MetricSpace X] [ProperSpace X]
    [TopologicalSpace Y] [FirstCountableTopology Y]
    {uk : ℕ → X → Y → EReal} {u : X → Y → EReal}
    {Φk : ℕ → Y → Set X} {Φ : Y → Set X}
    (hu : TendstoCont (fun k (p : X × Y) ↦ uk k p.1 p.2) (fun p : X × Y ↦ u p.1 p.2))
    (hΦ : TendstoGraph Φk Φ)
    (heub : IsEub Φk) :
    IsEub (fun k ↦ solMap (uk k) (Φk k)) ∧
      Bornology.IsBounded (⋃ y : Y, solMap u Φ y) ∧
      IsCompactValued (solMap u Φ) := by
  have hS_eub : IsEub (fun k ↦ solMap (uk k) (Φk k)) := prop_elb_cont1.2.1 heub
  have hΦ_bdd : Bornology.IsBounded (⋃ y : Y, Φ y) :=
    prop_elb_cont.2.2.2 heub (fun y ↦ (hΦ.1 y).symm.subset)
  have hS_bdd : Bornology.IsBounded (⋃ y : Y, solMap u Φ y) :=
    hΦ_bdd.subset (iUnion_mono fun y ↦ solMap_subset u Φ y)
  have hu_cont : Continuous (fun p : X × Y ↦ u p.1 p.2) := hu.continuous
  have hΦ_closed : IsClosedValued Φ := isClosedValued_of_isClosedGraph hΦ.isClosedGraph
  have hS_comp : IsCompactValued (solMap u Φ) := fun y ↦ by
    have hSy_closed : IsClosed (solMap u Φ y) := by
      have heq : solMap u Φ y = Φ y ∩ {x | valueFn u Φ y ≤ u x y} := by
        ext x
        simp only [mem_solMap_iff, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun ⟨hxΦ, hval⟩ ↦ ⟨hxΦ, hval.ge⟩,
          fun ⟨hxΦ, hle⟩ ↦ ⟨hxΦ, le_antisymm (le_valueFn hxΦ) hle⟩⟩
      rw [heq]
      have hu_y_usc : UpperSemicontinuous (fun x ↦ u x y) :=
        hu_cont.upperSemicontinuous.comp (Continuous.prodMk_left y)
      exact (hΦ_closed y).inter (hu_y_usc.isClosed_preimage (valueFn u Φ y))
    have hSy_bdd : Bornology.IsBounded (solMap u Φ y) :=
      hS_bdd.subset (subset_iUnion (fun y' ↦ solMap u Φ y') y)
    rcases (solMap u Φ y).eq_empty_or_nonempty with hemp | ⟨x₀, _⟩
    · rw [hemp]; exact isCompact_empty
    · obtain ⟨R, hR⟩ := hSy_bdd.subset_closedBall x₀
      exact (isCompact_closedBall x₀ R).of_isClosed_subset hSy_closed hR
  exact ⟨hS_eub, hS_bdd, hS_comp⟩

/-- Hypo-convergence $v^k \xrightarrow{h} v$, eventual local boundedness of $\{S^k\}$, and
existence of a recovery parameter sequence $y^k \to y$ with $v^k(y^k) \to v(y)$ and
$\limsup_k S^k(y^k) \subseteq S(y)$ under $u^k \xrightarrow{c} u$, $\Phi^k \xrightarrow{g} \Phi$,
and eventual local boundedness of $\{\Phi^k\}$. -/
theorem theorem_MT1_b {X Y : Type*}
    [MetricSpace X] [ProperSpace X]
    [TopologicalSpace Y] [FirstCountableTopology Y]
    {uk : ℕ → X → Y → EReal} {u : X → Y → EReal}
    {Φk : ℕ → Y → Set X} {Φ : Y → Set X}
    (hu : TendstoCont (fun k (p : X × Y) ↦ uk k p.1 p.2) (fun p : X × Y ↦ u p.1 p.2))
    (hΦ : TendstoGraph Φk Φ)
    (helb : IsElb Φk) :
    (TendstoHypo (fun k ↦ valueFn (uk k) (Φk k)) (valueFn u Φ) ∧
      IsElb (fun k ↦ solMap (uk k) (Φk k))) ∧
    (∀ y : Y, ∃ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) ∧
      Tendsto (fun k ↦ valueFn (uk k) (Φk k) (yk k)) atTop (𝓝 (valueFn u Φ y)) ∧
      TopologicalSpace.seqSetLimsup (fun k ↦ solMap (uk k) (Φk k) (yk k)) ⊆ solMap u Φ y) := by
  have hu_cont : Continuous (fun p : X × Y ↦ u p.1 p.2) := hu.continuous
  have hu_ch := tendstoCont_iff_hLimsup_le_and_le_eLiminf.mp hu
  have hΦ_closed : IsClosedValued Φ := isClosedValued_of_isClosedGraph hΦ.isClosedGraph
  have hΦ_comp : IsCompactValued Φ := fun y ↦ by
    obtain ⟨V, hV, N₀, hB⟩ := isElb_iff_exists_nhds.mp helb y
    have hΦy_bdd : Bornology.IsBounded (Φ y) := by
      refine hB.closure.subset ?_
      intro x hx
      obtain ⟨yk, xk, hyk, hxk, hev⟩ := mem_gLiminf_iff_exists_seq.mp ((hΦ.1 y).symm.subset hx)
      rw [mem_closure_iff_nhds]
      intro W hW
      obtain ⟨k, hk0, hkV, hxkW, hxkΦ⟩ := (eventually_ge_atTop N₀ |>.and
        ((hyk.eventually hV).and ((hxk.eventually hW).and hev))).exists
      exact ⟨xk k, hxkW, mem_iUnion₂.mpr ⟨k, hk0, mem_iUnion₂.mpr ⟨yk k, hkV, hxkΦ⟩⟩⟩
    rcases (Φ y).eq_empty_or_nonempty with hemp | ⟨x₀, _⟩
    · rw [hemp]; exact isCompact_empty
    · obtain ⟨R, hR⟩ := hΦy_bdd.subset_closedBall x₀
      exact (isCompact_closedBall x₀ R).of_isClosed_subset (hΦ_closed y) hR
  have husc_y : ∀ y : Y, UpperSemicontinuous (fun x ↦ u x y) := fun y ↦
    hu_cont.upperSemicontinuous.comp (Continuous.prodMk_left y)
  have h_h_le : valueFn u Φ ≤ hLiminf (fun k ↦ valueFn (uk k) (Φk k)) :=
    prop_main0_a hu_ch.2 (fun y ↦ (hΦ.1 y).symm.subset) hΦ_comp husc_y
  have h_le_h : hLimsup (fun k ↦ valueFn (uk k) (Φk k)) ≤ valueFn u Φ :=
    prop_main1 hu_ch.1 (fun y ↦ (hΦ.2 y).symm.subset) helb
  have hhypo : TendstoHypo (fun k ↦ valueFn (uk k) (Φk k)) (valueFn u Φ) :=
    tendstoHypo_iff_le_hLiminf_and_hLimsup_le.mpr ⟨h_h_le, h_le_h⟩
  refine ⟨⟨hhypo, prop_elb_cont1.1 helb⟩, fun y ↦ ?_⟩
  obtain ⟨yk, hyk, hval_lim⟩ := hhypo.exists_tendsto y
  refine ⟨yk, hyk, hval_lim, fun x hx ↦ ?_⟩
  obtain ⟨φ, xj, hφ, hxj, hxmem⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hx
  have hxΦ : x ∈ Φ y := (hΦ.2 y).symm.subset (mem_gLimsup_iff_exists_subseq.mpr
    ⟨φ, fun j ↦ yk (φ j), xj, hφ, hyk.comp hφ.tendsto_atTop, hxj, fun j ↦ (hxmem j).1⟩)
  have hval_sub : Tendsto (fun j ↦ uk (φ j) (xj j) (yk (φ j))) atTop (𝓝 (u x y)) :=
    prop_c_convergence_subseq.mp hu (x, y) φ
      (fun j ↦ (xj j, yk (φ j))) hφ (hxj.prodMk_nhds (hyk.comp hφ.tendsto_atTop))
  have hval_eq_sub : (fun j ↦ uk (φ j) (xj j) (yk (φ j))) =
      fun j ↦ valueFn (uk (φ j)) (Φk (φ j)) (yk (φ j)) :=
    funext fun j ↦ (hxmem j).2
  have hval_sub' : Tendsto (fun j ↦ uk (φ j) (xj j) (yk (φ j))) atTop (𝓝 (valueFn u Φ y)) := by
    rw [hval_eq_sub]
    exact hval_lim.comp hφ.tendsto_atTop
  have heq_val : valueFn u Φ y = u x y := tendsto_nhds_unique hval_sub' hval_sub
  exact ⟨hxΦ, heq_val.symm⟩

/-- Nonempty compact outer limits $\limsup_k S^k(y^k)$ along every $y^k \to y$ and nonempty
intersection $(g\text{-}\limsup_k S^k)(y) \cap S(y) \ne \emptyset$ under $u^k \xrightarrow{c} u$,
$\Phi^k \xrightarrow{g} \Phi$, eventual local boundedness and eventual nonempty-valuedness of
$\{\Phi^k\}$, closed fibers of $\Phi^k$, and upper semicontinuity of $u^k(\cdot, y)$. -/
theorem cor_stability_c_g {X Y : Type*}
    [MetricSpace X] [ProperSpace X]
    [TopologicalSpace Y] [FirstCountableTopology Y]
    {uk : ℕ → X → Y → EReal} {u : X → Y → EReal}
    {Φk : ℕ → Y → Set X} {Φ : Y → Set X}
    (hu : TendstoCont (fun k (p : X × Y) ↦ uk k p.1 p.2) (fun p : X × Y ↦ u p.1 p.2))
    (hΦ : TendstoGraph Φk Φ)
    (helb : IsElb Φk) (henv : IsEnv Φk)
    (hclosed : ∀ k : ℕ, IsClosedValued (Φk k))
    (husc : ∀ k : ℕ, ∀ y : Y, UpperSemicontinuous (fun x ↦ uk k x y)) :
    (∀ y : Y, ∀ yk : ℕ → Y, Tendsto yk atTop (𝓝 y) →
      (TopologicalSpace.seqSetLimsup (fun k ↦ solMap (uk k) (Φk k) (yk k))).Nonempty ∧
        IsCompact (TopologicalSpace.seqSetLimsup (fun k ↦ solMap (uk k) (Φk k) (yk k)))) ∧
    (∀ y : Y, (gLimsup (fun k ↦ solMap (uk k) (Φk k)) y ∩ solMap u Φ y).Nonempty) := by
  have hselb_Φ : IsSelb Φk := helb.isSelb_of_isEnv henv
  have hselb_S : IsSelb (fun k ↦ solMap (uk k) (Φk k)) :=
    prop_elb_cont1.2.2 hselb_Φ hclosed husc
  refine ⟨fun y yk hyk ↦ (prop_elb_cont (Ψ := solMap u Φ)).2.1 hselb_S y yk hyk, fun y ↦ ?_⟩
  obtain ⟨yk, hyk, _, hS_sub⟩ := (theorem_MT1_b hu hΦ helb).2 y
  obtain ⟨x, hx⟩ := ((prop_elb_cont (Ψ := solMap u Φ)).2.1 hselb_S y yk hyk).1
  exact ⟨x, seqSetLimsup_subset_gLimsup (fun k ↦ solMap (uk k) (Φk k)) hyk hx, hS_sub hx⟩

end Papers.arxiv_2608_25789
