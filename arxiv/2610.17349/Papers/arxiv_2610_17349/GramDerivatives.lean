module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Dundulis, Ramūnas Garunkštis,
   Antanas Laurinčikas, Raivydas Šimėnas, "Higher derivatives of the Gram function",
   arXiv:2610.17349, https://arxiv.org/abs/2610.17349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17349.GramAsymptotics

import PaperLib.Dynamics.NonautonomousDichotomy.FlatFlowBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Higher Derivatives of the Gram Function

This module establishes the asymptotic expansion of the $n$-th derivative $t_u^{(n)}$ of the Gram
function for all $n \ge 2$ (`theorem:gramnthderivative`) via strong induction and Faà di Bruno's
formula applied to $\vartheta(t_u) = (u - 1)\pi$, together with the unified $O$-bound for
$t_u^{(k)}$ ($k \ge 1$) and $C^\infty$ regularity of $t_u^n$ on $(u_0, \infty)$.

## Main declarations

- `Papers.arxiv_2610_17349.isLittleO_iteratedDeriv_gram_sub`:
  $t_u^{(n)} = \frac{(-1)^{n+1} 2\pi (n-2)!}{u^{n-1} \log^2 u}\left(1 + (2 + o(1))
  \frac{\log\log u}{\log u}\right)$ for $n \ge 2$.
- `Papers.arxiv_2610_17349.isBigO_iteratedDeriv_gram`: unified $O$-bound for $t_u^{(k)}$,
  $k \ge 1$.
- `Papers.arxiv_2610_17349.contDiffOn_gram_pow`: $C^\infty$ regularity of $t_u^n$ on
  $(u_0, \infty)$.

## Source correspondence

Compiled source `gramderivatives.tex` (`arXiv:2610.17349`):
- Section 1 (`theorem:gramnthderivative`, lines 193–201): asymptotic expansion of $t_u^{(n)}$.
- Section 3 (`Proof of Theorem \ref{theorem:gramnthderivative}`, lines 321–388): inductive Faà di
  Bruno proof of `isLittleO_iteratedDeriv_gram_sub`.
-/

open Asymptotics Filter Set
open scoped Topology

namespace Papers.arxiv_2610_17349

public section

/-! ### Extremal `OrderedFinpartition` lemmas -/

private def indiscreteFinpartition (m : ℕ) (hm : 1 ≤ m) : OrderedFinpartition m where
  length := 1
  partSize _ := m
  partSize_pos _ := hm
  emb _ i := ⟨i.1, i.2⟩
  emb_strictMono _ _ _ h := h
  parts_strictMono := Subsingleton.strictMono _
  disjoint := fun a _ b _ hab ↦ False.elim (hab (Subsingleton.elim a b))
  cover x := ⟨0, ⟨⟨x.1, x.2⟩, rfl⟩⟩

private lemma orderedFinpartition_eq_indiscrete {m : ℕ} (hm : 1 ≤ m)
    {c : OrderedFinpartition m} (hlen : c.length = 1) :
    c = indiscreteFinpartition m hm :=
  Dynamics.orderedFinpartition_subsingleton_length_eq_one hlen rfl

private lemma fin_val_eq_of_heq {a b : ℕ} (hab : a = b) {x : Fin a} {y : Fin b}
    (h : x ≍ y) : x.1 = y.1 := by
  subst hab
  exact congrArg Fin.val (eq_of_heq h)

/-- An `OrderedFinpartition m` with `m` parts equals `OrderedFinpartition.atomic m`. -/
lemma orderedFinpartition_eq_atomic {m : ℕ}
    {c : OrderedFinpartition m} (hlen : c.length = m) :
    c = OrderedFinpartition.atomic m := by
  have hsum := Dynamics.orderedFinpartition_sum_partSize c
  have hps : ∀ j : Fin c.length, c.partSize j = 1 := by
    have hsub : ∑ j : Fin c.length, (c.partSize j - 1) = 0 := by
      have h1 : ∑ j : Fin c.length, c.partSize j =
          ∑ j : Fin c.length, ((c.partSize j - 1) + 1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have := c.partSize_pos j
        omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at hsum
      omega
    rw [Finset.sum_eq_zero_iff] at hsub
    intro j
    have := hsub j (Finset.mem_univ j)
    have := c.partSize_pos j
    omega
  have hstep : ∀ (r : ℕ) (hr : r + 1 < c.length),
      (c.emb ⟨r, by omega⟩ ⟨0, c.partSize_pos _⟩).1 <
        (c.emb ⟨r + 1, hr⟩ ⟨0, c.partSize_pos _⟩).1 := by
    intro r hr
    have hlt := c.parts_strictMono
      (a := ⟨r, by omega⟩) (b := ⟨r + 1, hr⟩) (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
    have heq1 : (⟨c.partSize ⟨r, by omega⟩ - 1,
        Nat.sub_one_lt_of_lt (c.partSize_pos _)⟩ : Fin (c.partSize ⟨r, by omega⟩)) =
        ⟨0, c.partSize_pos _⟩ := by
      ext; dsimp only; have := hps ⟨r, by omega⟩; omega
    have heq2 : (⟨c.partSize ⟨r + 1, hr⟩ - 1,
        Nat.sub_one_lt_of_lt (c.partSize_pos _)⟩ : Fin (c.partSize ⟨r + 1, hr⟩)) =
        ⟨0, c.partSize_pos _⟩ := by
      ext; dsimp only; have := hps ⟨r + 1, hr⟩; omega
    have hlt' : c.emb ⟨r, by omega⟩ ⟨0, c.partSize_pos _⟩ <
        c.emb ⟨r + 1, hr⟩ ⟨0, c.partSize_pos _⟩ := by
      simpa only [heq1, heq2] using hlt
    exact Fin.mk_lt_mk.mp hlt'
  have hval : ∀ (k : Fin c.length) (i : Fin (c.partSize k)), (c.emb k i).1 = k.1 := by
    have hlo : ∀ r : ℕ, (hr : r < c.length) →
        r ≤ (c.emb ⟨r, hr⟩ ⟨0, c.partSize_pos ⟨r, hr⟩⟩).1 := by
      intro r
      induction r with
      | zero => intro _; exact Nat.zero_le _
      | succ r ih =>
        intro hr
        have hlt := hstep r hr
        have := ih (by omega)
        omega
    have hhi : ∀ d : ℕ, ∀ r : ℕ, (hr : r < c.length) → r + d = c.length - 1 →
        (c.emb ⟨r, hr⟩ ⟨0, c.partSize_pos ⟨r, hr⟩⟩).1 ≤ r := by
      intro d
      induction d with
      | zero =>
        intro r hr hrd
        have hlt_m := (c.emb ⟨r, hr⟩ ⟨0, c.partSize_pos ⟨r, hr⟩⟩).2
        omega
      | succ d ih =>
        intro r hr hrd
        have hlt := hstep r (by omega)
        have := ih (r + 1) (by omega) (by omega)
        omega
    intro k i
    have hi0 : i = ⟨0, c.partSize_pos k⟩ := by
      ext; have := hps k; have := i.2; omega
    rw [hi0]
    exact Nat.le_antisymm (hhi (c.length - 1 - k.1) k.1 k.2 (by omega)) (hlo k.1 k.2)
  refine OrderedFinpartition.ext hlen ?_ ?_
  · refine Function.hfunext (by rw [hlen]; rfl) fun j₁ j₂ _ ↦ ?_
    exact heq_of_eq (hps j₁)
  · refine Function.hfunext (by rw [hlen]; rfl) fun k₁ k₂ hk ↦ ?_
    have hps_k : c.partSize k₁ = (OrderedFinpartition.atomic m).partSize k₂ := hps k₁
    refine Function.hfunext (by rw [hps_k]) fun i₁ i₂ _ ↦ ?_
    refine heq_of_eq (Fin.ext ?_)
    rw [hval k₁ i₁]
    simpa [OrderedFinpartition.atomic] using fin_val_eq_of_heq hlen hk

private lemma sum_orderedFinpartition_split {m : ℕ} (hm : 2 ≤ m)
    (F : OrderedFinpartition m → ℝ) :
    ∑ c : OrderedFinpartition m, F c =
      F (indiscreteFinpartition m (by omega)) + F (OrderedFinpartition.atomic m) +
        ∑ c ∈ Finset.univ.filter fun c : OrderedFinpartition m ↦
          2 ≤ c.length ∧ c.length < m, F c := by
  let S₁ : Finset (OrderedFinpartition m) :=
    Finset.univ.filter fun c ↦ c.length = 1
  let Sₘ : Finset (OrderedFinpartition m) :=
    Finset.univ.filter fun c ↦ c.length = m
  let Smid : Finset (OrderedFinpartition m) :=
    Finset.univ.filter fun c ↦ 2 ≤ c.length ∧ c.length < m
  have hS₁ : S₁ = {indiscreteFinpartition m (by omega)} := by
    ext c
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨orderedFinpartition_eq_indiscrete (by omega), fun h ↦ h ▸ rfl⟩
  have hSₘ : Sₘ = {OrderedFinpartition.atomic m} := by
    ext c
    simp only [Sₘ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨orderedFinpartition_eq_atomic, fun h ↦ h ▸ OrderedFinpartition.atomic_length m⟩
  have hunion : (Finset.univ : Finset (OrderedFinpartition m)) = (S₁ ∪ Sₘ) ∪ Smid := by
    ext c
    simp only [Finset.mem_univ, true_iff, Finset.mem_union, S₁, Sₘ, Smid, Finset.mem_filter,
      true_and]
    have hpos := c.length_pos
    have hle := c.length_le
    omega
  have hdisj₁ : Disjoint S₁ Sₘ := by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    simp only [S₁, Sₘ, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    omega
  have hdisj₂ : Disjoint (S₁ ∪ Sₘ) Smid := by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    simp only [Finset.mem_union, S₁, Sₘ, Smid, Finset.mem_filter, Finset.mem_univ, true_and]
      at hc₁ hc₂
    omega
  conv_lhs => rw [hunion]
  rw [Finset.sum_union hdisj₂, Finset.sum_union hdisj₁, hS₁, hSₘ,
    Finset.sum_singleton, Finset.sum_singleton]

/-- Count of singleton parts and sum of excess sizes over parts of size at least `2` in an
`OrderedFinpartition m`. -/
lemma partition_part_counts {m : ℕ} (c : OrderedFinpartition m) :
    let S₁ := Finset.univ.filter fun j : Fin c.length ↦ c.partSize j = 1
    let S₂ := Finset.univ.filter fun j : Fin c.length ↦ 2 ≤ c.partSize j
    S₁.card + S₂.card = c.length ∧
    ∑ j ∈ S₂, (c.partSize j - 1) = m - c.length := by
  intro S₁ S₂
  have hcomp : S₂ = Finset.univ.filter fun j : Fin c.length ↦ ¬ c.partSize j = 1 := by
    ext j
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    have := c.partSize_pos j
    omega
  have hcard : S₁.card + S₂.card = c.length := by
    rw [hcomp, Finset.card_filter_add_card_filter_not]
    simp
  refine ⟨hcard, ?_⟩
  have hsum := Dynamics.orderedFinpartition_sum_partSize c
  have htot : ∑ j : Fin c.length, (c.partSize j - 1) = m - c.length := by
    have h1 : ∑ j : Fin c.length, c.partSize j =
        ∑ j : Fin c.length, ((c.partSize j - 1) + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have := c.partSize_pos j
      omega
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hsum
    omega
  rw [← htot]
  refine Finset.sum_subset (f := fun j : Fin c.length ↦ c.partSize j - 1)
    (Finset.subset_univ S₂) fun j _ hj ↦ ?_
  simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
  have := c.partSize_pos j
  omega

/-! ### Asymptotic algebra for $(1 + (c + o(1)) \frac{\log\log u}{\log u})$ -/

/-- The iterated-logarithm ratio $\frac{\log\log u}{\log u}$. -/
@[expose] noncomputable def llRatio (u : ℝ) : ℝ :=
  Real.log (Real.log u) / Real.log u

/-- Unfolding identity for `llRatio`. -/
theorem llRatio_def (u : ℝ) :
    llRatio u = Real.log (Real.log u) / Real.log u := rfl

/-- Asymptotic expansion $f(u) = A(u)\left(1 + (c + o(1))\frac{\log\log u}{\log u}\right)$
as $u \to +\infty$. -/
@[expose] def HasLogLogAsymp (f A : ℝ → ℝ) (c : ℝ) : Prop :=
  (fun u ↦ f u - A u * (1 + c * llRatio u)) =o[atTop] (fun u ↦ A u * llRatio u)

/-- Characterization of `HasLogLogAsymp` in terms of `Asymptotics.IsLittleO`. -/
theorem hasLogLogAsymp_iff (f A : ℝ → ℝ) (c : ℝ) :
    HasLogLogAsymp f A c ↔
      (fun u ↦ f u - A u * (1 + c * llRatio u)) =o[atTop] (fun u ↦ A u * llRatio u) :=
  Iff.rfl

private lemma tendsto_llRatio_zero : Tendsto llRatio atTop (𝓝 0) := by
  have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    Real.tendsto_log_atTop
  refine h0.congr fun u ↦ ?_
  simp [llRatio, Function.comp_apply]

/-- $\frac{\log\log u}{\log u} = o(1)$ as $u \to +\infty$. -/
lemma isLittleO_llRatio_one : llRatio =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [tendsto_llRatio_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) hc)] with u hu
  simpa [Real.norm_eq_abs] using hu.le

private lemma isLittleO_llRatio_sq : (fun u ↦ llRatio u ^ 2) =o[atTop] llRatio := by
  have hmul := isLittleO_llRatio_one.mul_isBigO (isBigO_refl llRatio atTop)
  refine hmul.congr' ?_ ?_
  · filter_upwards with u; ring
  · filter_upwards with u; ring

/-- Multiplication rule for `HasLogLogAsymp`: the coefficients of $\frac{\log\log u}{\log u}$
add when multiplying two asymptotic expansions. -/
lemma hasLogLogAsymp_mul {f₁ f₂ A₁ A₂ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hf₁ : HasLogLogAsymp f₁ A₁ c₁) (hf₂ : HasLogLogAsymp f₂ A₂ c₂)
    (hA₁ : ∀ᶠ u in atTop, A₁ u ≠ 0) (hA₂ : ∀ᶠ u in atTop, A₂ u ≠ 0) :
    HasLogLogAsymp (fun u ↦ f₁ u * f₂ u) (fun u ↦ A₁ u * A₂ u) (c₁ + c₂) := by
  let r₁ : ℝ → ℝ := fun u ↦ (f₁ u - A₁ u * (1 + c₁ * llRatio u)) / A₁ u
  let r₂ : ℝ → ℝ := fun u ↦ (f₂ u - A₂ u * (1 + c₂ * llRatio u)) / A₂ u
  have hr₁ : r₁ =o[atTop] llRatio := by
    change _ =o[atTop] _ at hf₁ ⊢
    rw [isLittleO_iff] at hf₁ ⊢
    intro ε hε
    filter_upwards [hf₁ hε, hA₁] with u hu h1
    dsimp [r₁]
    rw [abs_div, div_le_iff₀ (abs_pos.mpr h1)]
    simpa [Real.norm_eq_abs, abs_mul, mul_assoc, mul_left_comm, mul_comm] using hu
  have hr₂ : r₂ =o[atTop] llRatio := by
    change _ =o[atTop] _ at hf₂ ⊢
    rw [isLittleO_iff] at hf₂ ⊢
    intro ε hε
    filter_upwards [hf₂ hε, hA₂] with u hu h2
    dsimp [r₂]
    rw [abs_div, div_le_iff₀ (abs_pos.mpr h2)]
    simpa [Real.norm_eq_abs, abs_mul, mul_assoc, mul_left_comm, mul_comm] using hu
  have hq₁ : (fun u ↦ c₁ * llRatio u + r₁ u) =O[atTop] llRatio :=
    ((isBigO_refl llRatio atTop).const_mul_left c₁).add hr₁.isBigO
  have hq₂ : (fun u ↦ c₂ * llRatio u + r₂ u) =O[atTop] llRatio :=
    ((isBigO_refl llRatio atTop).const_mul_left c₂).add hr₂.isBigO
  have hprod_lo : (fun u ↦ (c₁ * llRatio u + r₁ u) * (c₂ * llRatio u + r₂ u)) =o[atTop] llRatio :=
    (hq₁.mul hq₂).trans_isLittleO (by simpa [sq] using isLittleO_llRatio_sq)
  have hrem : (fun u ↦ r₁ u + r₂ u + (c₁ * llRatio u + r₁ u) * (c₂ * llRatio u + r₂ u))
      =o[atTop] llRatio := (hr₁.add hr₂).add hprod_lo
  have hmul := (isBigO_refl (fun u ↦ A₁ u * A₂ u) atTop).mul_isLittleO hrem
  refine hmul.congr' ?_ ?_
  · filter_upwards [hA₁, hA₂] with u h1 h2
    dsimp [r₁, r₂]
    field_simp [h1, h2]
    ring
  · filter_upwards with u
    ring

/-- Power rule for `HasLogLogAsymp`: raising to the $k$-th power scales the coefficient by $k$. -/
lemma hasLogLogAsymp_pow {f A : ℝ → ℝ} {c : ℝ}
    (hf : HasLogLogAsymp f A c) (hA : ∀ᶠ u in atTop, A u ≠ 0) (k : ℕ) :
    HasLogLogAsymp (fun u ↦ f u ^ k) (fun u ↦ A u ^ k) ((k : ℝ) * c) := by
  induction k with
  | zero =>
    unfold HasLogLogAsymp
    simp
  | succ k ih =>
    have hAk : ∀ᶠ u in atTop, A u ^ k ≠ 0 := by
      filter_upwards [hA] with u hu
      exact pow_ne_zero k hu
    have hm := hasLogLogAsymp_mul ih hf hAk hA
    refine hm.congr' ?_ ?_
    · filter_upwards with u
      push_cast
      ring
    · filter_upwards with u
      ring

private lemma hasLogLogAsymp_inv {f A : ℝ → ℝ} {c : ℝ}
    (hf : HasLogLogAsymp f A c) (hA : ∀ᶠ u in atTop, A u ≠ 0) :
    HasLogLogAsymp (fun u ↦ (f u)⁻¹) (fun u ↦ (A u)⁻¹) (-c) := by
  let r : ℝ → ℝ := fun u ↦ (f u - A u * (1 + c * llRatio u)) / A u
  have hr : r =o[atTop] llRatio := by
    change _ =o[atTop] _ at hf ⊢
    rw [isLittleO_iff] at hf ⊢
    intro ε hε
    filter_upwards [hf hε, hA] with u hu h1
    dsimp [r]
    rw [abs_div, div_le_iff₀ (abs_pos.mpr h1)]
    simpa [Real.norm_eq_abs, abs_mul, mul_assoc, mul_left_comm, mul_comm] using hu
  let x : ℝ → ℝ := fun u ↦ -(c * llRatio u + r u)
  have hx_bigO : x =O[atTop] llRatio :=
    (((isBigO_refl llRatio atTop).const_mul_left c).add hr.isBigO).neg_left
  have hx_tendsto : Tendsto x atTop (𝓝 0) :=
    (hx_bigO.trans_isLittleO isLittleO_llRatio_one).tendsto_zero_of_tendsto tendsto_const_nhds
  have hx_half : ∀ᶠ u in atTop, |x u| ≤ 1 / 2 := by
    filter_upwards [hx_tendsto.eventually
      (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with u hu
    simpa [Real.dist_eq] using hu
  have hx2_lo : (fun u ↦ x u ^ 2 / (1 - x u)) =o[atTop] llRatio := by
    have hsq : (fun u ↦ x u ^ 2) =O[atTop] (fun u ↦ llRatio u ^ 2) := by
      simpa [sq] using hx_bigO.mul hx_bigO
    have hdiv : (fun u ↦ x u ^ 2 / (1 - x u)) =O[atTop] (fun u ↦ x u ^ 2) := by
      rw [isBigO_iff]
      refine ⟨2, ?_⟩
      filter_upwards [hx_half] with u hu
      have h1x : 1 / 2 ≤ 1 - x u := by linarith [(abs_le.mp hu).2]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 1 - x u), Real.norm_eq_abs,
        div_le_iff₀ (by linarith : 0 < 1 - x u)]
      nlinarith [abs_nonneg (x u ^ 2)]
    exact (hdiv.trans hsq).trans_isLittleO isLittleO_llRatio_sq
  have hrem : (fun u ↦ x u ^ 2 / (1 - x u) - r u) =o[atTop] llRatio := hx2_lo.sub hr
  have hmul := (isBigO_refl (fun u ↦ (A u)⁻¹) atTop).mul_isLittleO hrem
  refine hmul.congr' ?_ ?_
  · filter_upwards [hA, hx_half] with u h1 hu
    have h1x_ne : 1 - x u ≠ 0 := by linarith [(abs_le.mp hu).2]
    have hfx_eq : f u = A u * (1 - x u) := by
      dsimp [x, r]
      field_simp [h1]
      ring
    rw [hfx_eq]
    field_simp [h1, h1x_ne]
    ring
  · filter_upwards with u
    ring

/-- The Gram function $t_u$ satisfies `HasLogLogAsymp` with main term $\frac{2\pi u}{\log u}$
and secondary coefficient $1$. -/
lemma hasLogLogAsymp_gram :
    HasLogLogAsymp gram (fun u : ℝ ↦ 2 * Real.pi * u / Real.log u) 1 := by
  refine isLittleO_gram_sub.congr' ?_ ?_
  · filter_upwards with u
    simp only [llRatio, one_mul]
  · filter_upwards with u
    simp only [llRatio]

/-- The first derivative $t_u'$ satisfies `HasLogLogAsymp` with main term $\frac{2\pi}{\log u}$
and secondary coefficient $1$. -/
lemma hasLogLogAsymp_deriv_gram :
    HasLogLogAsymp (deriv gram) (fun u : ℝ ↦ 2 * Real.pi / Real.log u) 1 := by
  refine isLittleO_deriv_gram_sub.congr' ?_ ?_
  · filter_upwards with u
    simp only [llRatio, one_mul]
  · filter_upwards with u
    simp only [llRatio]

private lemma hasLogLogAsymp_inv_deriv_theta :
    HasLogLogAsymp (fun u : ℝ ↦ (deriv RiemannSiegel.theta (gram u))⁻¹)
      (fun u : ℝ ↦ 2 / Real.log u) 1 := by
  have hscaled :=
    (isBigO_refl (fun _ : ℝ ↦ Real.pi⁻¹) atTop).mul_isLittleO hasLogLogAsymp_deriv_gram
  refine hscaled.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop gramThreshold] with u hu
    rw [deriv_gram_eq hu]
    field_simp [Real.pi_ne_zero]
  · filter_upwards with u
    dsimp [llRatio]
    field_simp [Real.pi_ne_zero]

/-! ### Higher derivatives of the Gram function -/

private lemma gram_inv_isBigO :
    (fun u : ℝ ↦ (gram u)⁻¹) =O[atTop] (fun u : ℝ ↦ Real.log u / u) := by
  rw [isBigO_iff]
  refine ⟨3 / Real.pi, ?_⟩
  filter_upwards [eventually_gt_atTop gramThreshold, eventually_ge_atTop (Real.exp 8)] with u hu hu8
  have ht7 : 7 ≤ gram u := gram_mem_Ici (le_of_lt hu)
  have ht0 : 0 < gram u := by linarith
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 8) hu8
  have hlogu8 : 8 ≤ Real.log u := by
    have := Real.log_le_log (Real.exp_pos 8) hu8
    rwa [Real.log_exp] at this
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0),
    Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hu_pos)]
  have hst := RiemannSiegel.abs_theta_sub_asymp_le ht0
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [theta_gram (le_of_lt hu), Real.log_div ht0.ne' (by positivity),
    Real.log_mul hpi.ne' (Real.exp_ne_zero 1), Real.log_exp] at hst
  have herr : |2 * Real.pi * u / gram u - (Real.log (gram u) - Real.log (2 * Real.pi) - 1)| ≤
      16 / gram u := by
    have hdiff : 2 * Real.pi * u / gram u - (Real.log (gram u) - Real.log (2 * Real.pi) - 1) =
        (2 / gram u) * ((u - 1) * Real.pi -
          ((gram u / 2) * (Real.log (gram u) - (Real.log (2 * Real.pi) + 1)) -
            Real.pi / 8)) + (7 * Real.pi / 4) / gram u := by
      field_simp [ht0.ne']
      ring
    rw [hdiff]
    have h7pi_nn : 0 ≤ (7 * Real.pi / 4) / gram u := by have := Real.pi_pos; positivity
    have hpi_lt : 7 * Real.pi / 4 ≤ 6 := by linarith [Real.pi_lt_d2]
    calc
      |(2 / gram u) * ((u - 1) * Real.pi -
            ((gram u / 2) * (Real.log (gram u) - (Real.log (2 * Real.pi) + 1)) -
              Real.pi / 8)) + (7 * Real.pi / 4) / gram u|
          ≤ |(2 / gram u) * ((u - 1) * Real.pi -
              ((gram u / 2) * (Real.log (gram u) - (Real.log (2 * Real.pi) + 1)) -
                Real.pi / 8))| + |(7 * Real.pi / 4) / gram u| := abs_add_le _ _
      _ = (2 / gram u) * |(u - 1) * Real.pi -
              ((gram u / 2) * (Real.log (gram u) - (Real.log (2 * Real.pi) + 1)) -
                Real.pi / 8)| + (7 * Real.pi / 4) / gram u := by
            rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg h7pi_nn]
      _ ≤ (2 / gram u) * (5 / gram u) + 6 / gram u := by gcongr
      _ = 10 / gram u ^ 2 + 6 / gram u := by ring
      _ ≤ 10 / gram u + 6 / gram u := by
            have : gram u ≤ gram u ^ 2 := by nlinarith
            gcongr
      _ = 16 / gram u := by ring
  have h16 : 16 / gram u ≤ 3 := by rw [div_le_iff₀ ht0]; linarith
  obtain ⟨habs1, habs2⟩ := abs_le.mp herr
  have hpi_nn : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  have hlogt_pos : 1 ≤ Real.log (gram u) := by
    have h7e : Real.exp 1 ≤ 7 := by linarith [Real.exp_one_lt_d9]
    exact le_trans ((Real.le_log_iff_exp_le (by positivity)).mpr h7e)
      (Real.log_le_log (by positivity) ht7)
  have h4 : 2 * Real.pi * u ≤ 3 * Real.log (gram u) * gram u := by
    have hdiv : 2 * Real.pi * u / gram u ≤ 3 * Real.log (gram u) := by linarith
    exact (div_le_iff₀ ht0).mp hdiv
  have h3 : gram u ≤ 4 * Real.pi * u := by
    by_cases hgt : 150 ≤ gram u
    · have hexp4 : Real.exp 4 ≤ 150 := by
        have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h4pow : Real.exp 4 = Real.exp 1 ^ 4 := by
          rw [← Real.exp_nat_mul]
          norm_num
        calc
          Real.exp 4 = Real.exp 1 ^ 4 := h4pow
          _ ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
          _ ≤ 150 := by norm_num
      have hlogt4 : 4 ≤ Real.log (gram u) :=
        le_trans ((Real.le_log_iff_exp_le (by positivity)).mpr hexp4)
          (Real.log_le_log (by positivity) hgt)
      have h2pi_le : Real.log (2 * Real.pi) ≤ 2 := by
        have h1 : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
        have h2 : (7 : ℝ) ≤ Real.exp 2 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
          norm_num [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        exact (Real.log_le_iff_le_exp (by positivity)).mpr (le_trans h1 h2)
      have h16_half : 16 / gram u ≤ 1 / 2 := by
        rw [div_le_div_iff₀ ht0 (by norm_num)]
        linarith
      have hhalf_le : 1 / 2 ≤ 2 * Real.pi * u / gram u := by linarith
      rw [le_div_iff₀ ht0] at hhalf_le
      linarith
    · have hu_gt : 32 ≤ u := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 8) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      have := Real.two_le_pi
      nlinarith
  have hlogt_le2 : Real.log (gram u) ≤ 2 * Real.log u := by
    have h1 := Real.log_le_log ht0 h3
    rw [Real.log_mul (by positivity) hu_pos.ne'] at h1
    have hlog4pi : Real.log (4 * Real.pi) ≤ 4 := by
      have h1' : 4 * Real.pi ≤ 13 := by linarith [Real.pi_lt_d2]
      have h2' : (13 : ℝ) ≤ Real.exp 4 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      exact (Real.log_le_iff_le_exp (by positivity)).mpr (le_trans h1' h2')
    linarith
  have h5 : (Real.pi / 3) * (u / Real.log u) ≤ gram u := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  rw [inv_le_comm₀ ht0 (by positivity)]
  convert h5 using 1
  field_simp [Real.pi_ne_zero]

private lemma deriv_gram_isBigO :
    deriv gram =O[atTop] (fun u : ℝ ↦ (Real.log u)⁻¹) := by
  have h0 := hasLogLogAsymp_deriv_gram.isBigO
  have h1 : (fun u : ℝ ↦ (2 * Real.pi / Real.log u) * (1 + 1 * llRatio u)) =O[atTop]
      (fun u : ℝ ↦ (Real.log u)⁻¹) := by
    rw [isBigO_iff]
    refine ⟨4 * Real.pi, ?_⟩
    filter_upwards [eventually_ge_atTop (Real.exp 8)] with u hu
    have hlogu8 : 8 ≤ Real.log u := by
      have := Real.log_le_log (Real.exp_pos 8) hu
      rwa [Real.log_exp] at this
    have hlog_pos : 0 < Real.log u := by linarith
    have hll : |llRatio u| ≤ 1 := by
      dsimp [llRatio]
      rw [abs_div, abs_of_pos (Real.log_pos (by linarith)), abs_of_pos hlog_pos,
        div_le_one hlog_pos]
      have := Real.log_le_sub_one_of_pos hlog_pos
      linarith
    obtain ⟨hll1, hll2⟩ := abs_le.mp hll
    have h1ll : 0 ≤ 1 + llRatio u := by linarith
    have h1ll_le : 1 + llRatio u ≤ 2 := by linarith
    have hpos1 : 0 < 2 * Real.pi / Real.log u := div_pos (by positivity) hlog_pos
    have hpos2 : 0 < (Real.log u)⁻¹ := inv_pos.mpr hlog_pos
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_mul,
      abs_of_pos hpos1, abs_of_pos hpos2, abs_of_nonneg h1ll, div_eq_mul_inv]
    calc
      2 * Real.pi * (Real.log u)⁻¹ * (1 + llRatio u)
          ≤ 2 * Real.pi * (Real.log u)⁻¹ * 2 := by gcongr
      _ = 4 * Real.pi * (Real.log u)⁻¹ := by ring
  have h2 : (fun u : ℝ ↦ (2 * Real.pi / Real.log u) * llRatio u) =O[atTop]
      (fun u : ℝ ↦ (Real.log u)⁻¹) := by
    have hmul := (isBigO_refl (fun u : ℝ ↦ 2 * Real.pi / Real.log u) atTop).mul_isLittleO
      isLittleO_llRatio_one
    have hscale : (fun u : ℝ ↦ (2 * Real.pi / Real.log u) * 1) =O[atTop]
        (fun u : ℝ ↦ (Real.log u)⁻¹) := by
      rw [isBigO_iff]
      refine ⟨2 * Real.pi, ?_⟩
      filter_upwards [eventually_ge_atTop (Real.exp 8)] with u hu
      have hlogu8 : 8 ≤ Real.log u := by
        have := Real.log_le_log (Real.exp_pos 8) hu
        rwa [Real.log_exp] at this
      have hlog_pos : 0 < Real.log u := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_one, div_eq_mul_inv, abs_mul,
        abs_of_pos (by positivity), abs_of_pos (inv_pos.mpr hlog_pos)]
    exact hmul.isBigO.trans hscale
  have hadd := (h0.trans h2).add h1
  refine hadd.congr' ?_ EventuallyEq.rfl
  filter_upwards with u
  ring

private lemma iteratedDeriv_theta_comp_gram_isBigO {L : ℕ} (hL : 2 ≤ L) :
    (fun u : ℝ ↦ iteratedDeriv L RiemannSiegel.theta (gram u)) =O[atTop]
      (fun u : ℝ ↦ (Real.log u / u) ^ (L - 1)) := by
  have hth := (isBigO_iteratedDeriv_theta_sub hL).comp_tendsto tendsto_gram_atTop
  have hlead_th : (fun t : ℝ ↦ (-1 : ℝ) ^ L * ((L - 2).factorial : ℝ) * (1 / 2) *
      t ^ (1 - (L : ℝ))) =O[atTop] (fun t : ℝ ↦ t ^ (1 - (L : ℝ))) := by
    rw [isBigO_iff]
    refine ⟨((L - 2).factorial : ℝ) * (1 / 2), ?_⟩
    filter_upwards with t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have herr_th : (fun t : ℝ ↦ t ^ (-(L : ℝ) - 1)) =O[atTop] (fun t : ℝ ↦ t ^ (1 - (L : ℝ))) := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_pos (Real.rpow_pos_of_pos (by linarith) _),
      abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have htot_th : (fun u : ℝ ↦ iteratedDeriv L RiemannSiegel.theta (gram u)) =O[atTop]
      (fun u : ℝ ↦ (gram u) ^ (1 - (L : ℝ))) := by
    have h1 := (hth.trans (herr_th.comp_tendsto tendsto_gram_atTop)).add
      (hlead_th.comp_tendsto tendsto_gram_atTop)
    refine h1.congr' ?_ EventuallyEq.rfl
    filter_upwards with u
    simp only [Function.comp_apply]
    ring
  have hpow : (fun u : ℝ ↦ (gram u) ^ (1 - (L : ℝ))) =O[atTop]
      (fun u : ℝ ↦ (Real.log u / u) ^ (L - 1)) := by
    have hp := gram_inv_isBigO.pow (L - 1)
    refine hp.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop gramThreshold] with u hu
    have ht0 : 0 < gram u := by linarith [gram_mem_Ici (le_of_lt hu)]
    have hexp : (1 - (L : ℝ)) = -((L - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      ring
    rw [hexp, Real.rpow_neg ht0.le, Real.rpow_natCast, inv_pow]
  exact htot_th.trans hpow

/-- Asymptotic expansion of the $n$-th derivative of the Gram function for all $n \ge 2$:
$$
  t_u^{(n)} = \frac{(-1)^{n+1} 2\pi (n-2)!}{u^{n-1} \log^2 u}
    \left(1 + (2 + o(1)) \frac{\log\log u}{\log u}\right), \quad u \to +\infty.
$$
-/
theorem isLittleO_iteratedDeriv_gram_sub {n : ℕ} (hn : 2 ≤ n) :
    (fun u : ℝ ↦ iteratedDeriv n gram u -
        gramLeading n u * (1 + 2 * (Real.log (Real.log u) / Real.log u)))
      =o[atTop] (fun u : ℝ ↦ gramLeading n u * (Real.log (Real.log u) / Real.log u)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h_ih_bigO : ∀ k : ℕ, 2 ≤ k → k < n →
        iteratedDeriv k gram =O[atTop] (fun u : ℝ ↦ 1 / (u ^ (k - 1) * Real.log u ^ 2)) := by
      intro k hk2 hkn
      have hk := ih k hkn hk2
      have hlead_k : (fun u : ℝ ↦ gramLeading k u *
          (1 + 2 * (Real.log (Real.log u) / Real.log u))) =O[atTop]
          (fun u : ℝ ↦ 1 / (u ^ (k - 1) * Real.log u ^ 2)) := by
        rw [isBigO_iff]
        refine ⟨6 * Real.pi * ((k - 2).factorial : ℝ), ?_⟩
        filter_upwards [eventually_ge_atTop (Real.exp 8)] with u hu
        have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 8) hu
        have hlogu8 : 8 ≤ Real.log u := by
          have := Real.log_le_log (Real.exp_pos 8) hu
          rwa [Real.log_exp] at this
        have hll_pos : 0 < Real.log (Real.log u) := Real.log_pos (by linarith)
        have h1ll_nn : 0 ≤ 1 + 2 * (Real.log (Real.log u) / Real.log u) := by positivity
        have h1ll_le : 1 + 2 * Real.log (Real.log u) / Real.log u ≤ 3 := by
          have hle1 : 2 * Real.log (Real.log u) / Real.log u ≤ 2 := by
            rw [div_le_iff₀ (by linarith)]
            have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log u)
            linarith
          linarith
        have hden_pos : 0 < u ^ (k - 1) * Real.log u ^ 2 := by positivity
        rw [Real.norm_eq_abs, Real.norm_eq_abs, gramLeading_def, abs_mul, abs_div, abs_mul,
          abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (by positivity : 0 < 2 * Real.pi),
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hden_pos,
          abs_of_nonneg h1ll_nn, abs_of_pos (one_div_pos.mpr hden_pos),
          ← mul_div_assoc, div_mul_eq_mul_div, one_div, ← div_eq_mul_inv]
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        calc
          2 * Real.pi * ((k - 2).factorial : ℝ) *
              (1 + 2 * Real.log (Real.log u) / Real.log u)
              ≤ 2 * Real.pi * ((k - 2).factorial : ℝ) * 3 := by gcongr
          _ = 6 * Real.pi * ((k - 2).factorial : ℝ) := by ring
      have herr_k : (fun u : ℝ ↦ gramLeading k u * (Real.log (Real.log u) / Real.log u))
          =O[atTop] (fun u : ℝ ↦ 1 / (u ^ (k - 1) * Real.log u ^ 2)) := by
        have hmul :=
          ((isBigO_refl (gramLeading k) atTop).mul_isLittleO isLittleO_llRatio_one).isBigO
        have hgl : gramLeading k =O[atTop] (fun u : ℝ ↦ 1 / (u ^ (k - 1) * Real.log u ^ 2)) := by
          rw [isBigO_iff]
          refine ⟨2 * Real.pi * ((k - 2).factorial : ℝ), ?_⟩
          filter_upwards [eventually_ge_atTop (Real.exp 8)] with u hu
          have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 8) hu
          have hlogu8 : 8 ≤ Real.log u := by
            have := Real.log_le_log (Real.exp_pos 8) hu
            rwa [Real.log_exp] at this
          have hden_pos : 0 < u ^ (k - 1) * Real.log u ^ 2 := by positivity
          rw [Real.norm_eq_abs, Real.norm_eq_abs, gramLeading_def, abs_div, abs_mul, abs_mul,
            abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos (by positivity : 0 < 2 * Real.pi),
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hden_pos, abs_of_pos (by positivity),
            ← mul_div_assoc, mul_one]
        exact (hmul.congr' EventuallyEq.rfl
          (EventuallyEq.of_eq (funext fun u ↦ mul_one (gramLeading k u)))).trans hgl
      have htot := (hk.trans_isBigO herr_k).isBigO.add hlead_k
      refine htot.congr' ?_ EventuallyEq.rfl
      filter_upwards with u
      ring
    -- Faà di Bruno identity for θ ∘ gram at u > gramThreshold
    have hfaa : ∀ u : ℝ, gramThreshold < u →
        deriv RiemannSiegel.theta (gram u) * iteratedDeriv n gram u +
          iteratedDeriv n RiemannSiegel.theta (gram u) * deriv gram u ^ n +
          ∑ c ∈ Finset.univ.filter fun c : OrderedFinpartition n ↦
            2 ≤ c.length ∧ c.length < n,
            iteratedDeriv c.length RiemannSiegel.theta (gram u) *
              ∏ j, iteratedDeriv (c.partSize j) gram u = 0 := by
      intro u hu
      have hcomp_eq : iteratedDeriv n (RiemannSiegel.theta ∘ gram) u = 0 := by
        have hev : (RiemannSiegel.theta ∘ gram) =ᶠ[nhds u] fun v : ℝ ↦ (v - 1) * Real.pi := by
          filter_upwards [Ioi_mem_nhds hu] with v hv
          exact theta_gram (le_of_lt hv)
        rw [hev.iteratedDeriv_eq n]
        have hlin : (fun v : ℝ ↦ (v - 1) * Real.pi) = fun v : ℝ ↦ Real.pi * v + (-Real.pi) := by
          ext v; ring
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hzero_term : iteratedDeriv (m + 1) (fun _ : ℝ ↦ -Real.pi) u = 0 := by
          rw [iteratedDeriv_succ', deriv_const']
          simp
        have hlin_term : iteratedDeriv (m + 1) (fun x : ℝ ↦ Real.pi * x) u = 0 := by
          have hderiv_pi : (deriv fun x : ℝ ↦ Real.pi * x) = fun _ ↦ Real.pi := by
            ext x; simp
          rw [iteratedDeriv_succ', hderiv_pi, iteratedDeriv_const, ite_eq_right]
          intro hm0
          omega
        rw [hlin, iteratedDeriv_fun_add (contDiffAt_const.mul contDiffAt_id) contDiffAt_const,
          hlin_term, hzero_term, add_zero]
      have ht7 : 7 < gram u := by
        refine lt_of_le_of_ne (gram_mem_Ici (le_of_lt hu)) fun heq ↦ ?_
        have hth := theta_gram (le_of_lt hu)
        rw [← heq] at hth
        have hu_eq : u = gramThreshold := by
          rw [gramThreshold_def]
          calc
            u = (u - 1) * Real.pi / Real.pi + 1 := by field_simp [Real.pi_ne_zero]; ring
            _ = RiemannSiegel.theta 7 / Real.pi + 1 := by rw [hth]
        linarith
      have hθ_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) RiemannSiegel.theta (gram u) :=
        contDiffOn_riemannSiegelTheta.contDiffAt (Ioi_mem_nhds (by linarith))
      have hg_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) gram u :=
        contDiffOn_gram.contDiffAt (Ioi_mem_nhds hu)
      rw [← hcomp_eq, iteratedDeriv_comp_eq_sum_orderedFinpartition hθ_cd hg_cd
        (WithTop.coe_le_coe.mpr le_top), sum_orderedFinpartition_split hn]
      congr 1
      congr 1
      · change deriv RiemannSiegel.theta (gram u) * iteratedDeriv n gram u =
          iteratedDeriv 1 RiemannSiegel.theta (gram u) * ∏ _j : Fin 1, iteratedDeriv n gram u
        rw [iteratedDeriv_one, Fin.prod_univ_one]
      · change iteratedDeriv n RiemannSiegel.theta (gram u) * deriv gram u ^ n =
          iteratedDeriv n RiemannSiegel.theta (gram u) * ∏ _j : Fin n, iteratedDeriv 1 gram u
        rw [iteratedDeriv_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    -- Bound on the middle Faà di Bruno partitions 2 ≤ c.length < n
    have hmid_bigO : (fun u : ℝ ↦
        ∑ c ∈ Finset.univ.filter fun c : OrderedFinpartition n ↦
          2 ≤ c.length ∧ c.length < n,
          iteratedDeriv c.length RiemannSiegel.theta (gram u) *
            ∏ j, iteratedDeriv (c.partSize j) gram u) =O[atTop]
        (fun u : ℝ ↦ 1 / (u ^ (n - 1) * Real.log u ^ 2)) := by
      have hsum_fn : (∑ c ∈ Finset.univ.filter fun c : OrderedFinpartition n ↦
          2 ≤ c.length ∧ c.length < n,
          fun u : ℝ ↦ iteratedDeriv c.length RiemannSiegel.theta (gram u) *
            ∏ j, iteratedDeriv (c.partSize j) gram u) =O[atTop]
          (fun u : ℝ ↦ 1 / (u ^ (n - 1) * Real.log u ^ 2)) := by
        refine IsBigO.sum fun c hc ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rcases hc with ⟨hL2, hLn⟩
        let S₁ := Finset.univ.filter fun j : Fin c.length ↦ c.partSize j = 1
        let S₂ := Finset.univ.filter fun j : Fin c.length ↦ 2 ≤ c.partSize j
        obtain ⟨hcard, hsum2⟩ := partition_part_counts c
        change S₁.card + S₂.card = c.length at hcard
        change ∑ j ∈ S₂, (c.partSize j - 1) = n - c.length at hsum2
        have hS₂_pos : 1 ≤ S₂.card := by
          by_contra h0
          push Not at h0
          have hS₂0 : S₂.card = 0 := by omega
          have hS₁ : S₁ = Finset.univ := by
            apply Finset.eq_univ_of_card
            rw [Fintype.card_fin]
            omega
          have hsum := Dynamics.orderedFinpartition_sum_partSize c
          have hall1 : ∑ j : Fin c.length, c.partSize j = c.length := by
            calc
              ∑ j : Fin c.length, c.partSize j = ∑ _j : Fin c.length, 1 := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hj : j ∈ S₁ := by rw [hS₁]; exact Finset.mem_univ j
                simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact hj
              _ = c.length := by simp
          omega
        have hprod_split : ∀ u : ℝ,
            ∏ j : Fin c.length, iteratedDeriv (c.partSize j) gram u =
              (∏ _j ∈ S₁, deriv gram u) *
                (∏ j ∈ S₂, iteratedDeriv (c.partSize j) gram u) := by
          intro u
          have hunion : (Finset.univ : Finset (Fin c.length)) = S₁ ∪ S₂ := by
            ext j
            simp only [Finset.mem_univ, true_iff, Finset.mem_union, S₁, S₂, Finset.mem_filter,
              true_and]
            have := c.partSize_pos j
            omega
          have hdisj : Disjoint S₁ S₂ := by
            rw [Finset.disjoint_left]
            intro j hj₁ hj₂
            simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
            omega
          rw [hunion, Finset.prod_union hdisj]
          congr 1
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [hj, iteratedDeriv_one]
        have hS₁_bigO : (fun u : ℝ ↦ ∏ _j ∈ S₁, deriv gram u) =O[atTop]
            (fun u : ℝ ↦ (Real.log u)⁻¹ ^ S₁.card) := by
          simpa using deriv_gram_isBigO.pow S₁.card
        have hS₂_bigO : (fun u : ℝ ↦ ∏ j ∈ S₂, iteratedDeriv (c.partSize j) gram u) =O[atTop]
            (fun u : ℝ ↦ ∏ j ∈ S₂, (1 / (u ^ (c.partSize j - 1) * Real.log u ^ 2))) := by
          have hgen : ∀ s : Finset (Fin c.length), (∀ j ∈ s, 2 ≤ c.partSize j) →
              (fun u : ℝ ↦ ∏ j ∈ s, iteratedDeriv (c.partSize j) gram u) =O[atTop]
                (fun u : ℝ ↦ ∏ j ∈ s, (1 / (u ^ (c.partSize j - 1) * Real.log u ^ 2))) := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              intro _
              simp only [Finset.prod_empty]
              exact isBigO_refl _ _
            | @insert j s hj ihs =>
              intro hs
              simp only [Finset.prod_insert hj]
              exact (h_ih_bigO (c.partSize j) (hs j (Finset.mem_insert_self j s))
                (Dynamics.orderedFinpartition_partSize_lt_of_two_le_length hL2 j)).mul
                (ihs fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))
          exact hgen S₂ fun j hj ↦ (Finset.mem_filter.mp hj).2
        have hterm := (iteratedDeriv_theta_comp_gram_isBigO hL2).mul (hS₁_bigO.mul hS₂_bigO)
        have hbound_rhs : (fun u : ℝ ↦
            (Real.log u / u) ^ (c.length - 1) * ((Real.log u)⁻¹ ^ S₁.card *
              (∏ j ∈ S₂, (1 / (u ^ (c.partSize j - 1) * Real.log u ^ 2))))) =O[atTop]
            (fun u : ℝ ↦ 1 / (u ^ (n - 1) * Real.log u ^ 2)) := by
          rw [isBigO_iff]
          refine ⟨1, ?_⟩
          filter_upwards [eventually_ge_atTop (Real.exp 8)] with u hu
          have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 8) hu
          have hlogu8 : 8 ≤ Real.log u := by
            have := Real.log_le_log (Real.exp_pos 8) hu
            rwa [Real.log_exp] at this
          have hlogu_ne : Real.log u ≠ 0 := by linarith
          have hu_ne : u ≠ 0 := hu_pos.ne'
          have hprod_eq : (∏ j ∈ S₂, (1 / (u ^ (c.partSize j - 1) * Real.log u ^ 2))) =
              1 / (u ^ (n - c.length) * Real.log u ^ (2 * S₂.card)) := by
            simp only [one_div, Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_const,
              ← pow_mul]
            rw [Finset.prod_pow_eq_pow_sum, hsum2]
          rw [hprod_eq, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
            abs_of_pos (by positivity), abs_of_pos (by positivity)]
          have hexp_u : (c.length - 1) + (n - c.length) = n - 1 := by omega
          have hexp_log : S₁.card + 2 * S₂.card = (c.length - 1) + (S₂.card + 1) := by omega
          calc
            (Real.log u / u) ^ (c.length - 1) * ((Real.log u)⁻¹ ^ S₁.card *
                (1 / (u ^ (n - c.length) * Real.log u ^ (2 * S₂.card))))
                = Real.log u ^ (c.length - 1) / (u ^ ((c.length - 1) + (n - c.length)) *
                    Real.log u ^ (S₁.card + 2 * S₂.card)) := by
                  rw [div_pow, inv_pow, pow_add, pow_add]
                  field_simp [hu_ne, hlogu_ne]
            _ = Real.log u ^ (c.length - 1) / (u ^ (n - 1) *
                  (Real.log u ^ (c.length - 1) * Real.log u ^ (S₂.card + 1))) := by
                  rw [hexp_u, hexp_log, pow_add]
            _ = 1 / (u ^ (n - 1) * Real.log u ^ (S₂.card + 1)) := by
                  field_simp [hu_ne, hlogu_ne]
            _ ≤ 1 / (u ^ (n - 1) * Real.log u ^ 2) := by
                  have hlog1 : 1 ≤ Real.log u := by linarith
                  have hpow : Real.log u ^ 2 ≤ Real.log u ^ (S₂.card + 1) :=
                    pow_le_pow_right₀ hlog1 (by omega)
                  exact one_div_le_one_div_of_le (by positivity)
                    (mul_le_mul_of_nonneg_left hpow (by positivity))
        refine (hterm.congr' ?_ EventuallyEq.rfl).trans hbound_rhs
        filter_upwards with u
        rw [hprod_split u]
      refine hsum_fn.congr' ?_ EventuallyEq.rfl
      filter_upwards with u
      simp only [Finset.sum_apply]
    -- Main term asymptotic: -θ^{(n)}(t_u) * (t_u')^n / θ'(t_u)
    let A_th : ℝ → ℝ := fun u ↦ (-1 : ℝ) ^ (n + 1) * (((n - 2).factorial : ℝ) / 2) *
      (Real.log u / (2 * Real.pi * u)) ^ (n - 1)
    have hA_th_ne : ∀ᶠ u in atTop, A_th u ≠ 0 := by
      filter_upwards [eventually_ge_atTop (Real.exp 8)] with u hu
      have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 8) hu
      have hlogu8 : 8 ≤ Real.log u := by
        have := Real.log_le_log (Real.exp_pos 8) hu
        rwa [Real.log_exp] at this
      have hfac_ne : ((n - 2).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      dsimp [A_th]
      positivity
    have hasymp_th_n : HasLogLogAsymp
        (fun u : ℝ ↦ -iteratedDeriv n RiemannSiegel.theta (gram u))
        A_th (-(n - 1 : ℝ)) := by
      have hpow_inv := hasLogLogAsymp_pow
        (hasLogLogAsymp_inv hasLogLogAsymp_gram (by
          filter_upwards [eventually_ge_atTop (Real.exp 8)] with u hu
          have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 8) hu
          have hlogu8 : 8 ≤ Real.log u := by
            have := Real.log_le_log (Real.exp_pos 8) hu
            rwa [Real.log_exp] at this
          positivity))
        (by
          filter_upwards [eventually_ge_atTop (Real.exp 8)] with u hu
          have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 8) hu
          have hlogu8 : 8 ≤ Real.log u := by
            have := Real.log_le_log (Real.exp_pos 8) hu
            rwa [Real.log_exp] at this
          positivity)
        (n - 1)
      have hscaled : HasLogLogAsymp
          (fun u : ℝ ↦ (-1 : ℝ) ^ (n + 1) * (((n - 2).factorial : ℝ) / 2) *
            (gram u)⁻¹ ^ (n - 1))
          A_th (-(n - 1 : ℝ)) := by
        have hconst := (isBigO_refl
          (fun _ : ℝ ↦ (-1 : ℝ) ^ (n + 1) * (((n - 2).factorial : ℝ) / 2)) atTop).mul_isLittleO
          hpow_inv
        refine hconst.congr' ?_ ?_
        · filter_upwards with u
          simp only [A_th, inv_div, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          ring
        · filter_upwards with u
          simp only [A_th, inv_div]
          ring
      have herr_comp : (fun u : ℝ ↦ -iteratedDeriv n RiemannSiegel.theta (gram u) -
          (-1 : ℝ) ^ (n + 1) * (((n - 2).factorial : ℝ) / 2) * (gram u)⁻¹ ^ (n - 1)) =O[atTop]
          (fun u : ℝ ↦ (Real.log u / u) ^ (n + 1)) := by
        have h1 := ((isBigO_iteratedDeriv_theta_sub hn).neg_left).comp_tendsto tendsto_gram_atTop
        have h2 : (fun u : ℝ ↦ (gram u) ^ (-(n : ℝ) - 1)) =O[atTop]
            (fun u : ℝ ↦ (Real.log u / u) ^ (n + 1)) := by
          have hp := gram_inv_isBigO.pow (n + 1)
          refine hp.congr' ?_ EventuallyEq.rfl
          filter_upwards [eventually_gt_atTop gramThreshold] with u hu
          have ht0 : 0 < gram u := by linarith [gram_mem_Ici (le_of_lt hu)]
          have hexp : (-(n : ℝ) - 1) = -((n + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_one]
            ring
          rw [hexp, Real.rpow_neg ht0.le, Real.rpow_natCast, inv_pow]
        refine (h1.trans h2).congr' ?_ EventuallyEq.rfl
        filter_upwards [eventually_gt_atTop gramThreshold] with u hu
        have ht0 : 0 < gram u := by linarith [gram_mem_Ici (le_of_lt hu)]
        have hexp : (1 - (n : ℝ)) = -((n - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          ring
        simp only [Function.comp_apply, hexp, Real.rpow_neg ht0.le, Real.rpow_natCast, inv_pow,
          pow_succ]
        ring
      have herr_lo : (fun u : ℝ ↦ (Real.log u / u) ^ (n + 1)) =o[atTop]
          (fun u : ℝ ↦ A_th u * llRatio u) := by
        rw [isLittleO_iff]
        intro ε hε
        have hlim : Tendsto (fun u : ℝ ↦ (Real.log u) ^ 3 / u ^ 2) atTop (𝓝 0) := by
          have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
          have hsq : Tendsto (fun u : ℝ ↦ (Real.log u ^ 3 / u) * u⁻¹) atTop (𝓝 (0 * 0)) :=
            (h0.congr fun u ↦ by simp).mul tendsto_inv_atTop_zero
          rw [mul_zero] at hsq
          refine hsq.congr fun u ↦ ?_
          field_simp
        let C : ℝ := (((n - 2).factorial : ℝ) / 2) / (2 * Real.pi) ^ (n - 1)
        have hC_pos : 0 < C := by
          have : 0 < ((n - 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
          dsimp [C]; positivity
        filter_upwards [hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) (mul_pos hε hC_pos)),
          eventually_ge_atTop (Real.exp 8)] with u hu_lim hu
        have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 8) hu
        have hlogu8 : 8 ≤ Real.log u := by
          have := Real.log_le_log (Real.exp_pos 8) hu
          rwa [Real.log_exp] at this
        have hll_pos : 1 ≤ Real.log (Real.log u) :=
          (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
        have hbound : Real.log u ^ 3 / u ^ 2 ≤ ε * C := by
          have h1 : |Real.log u| ^ 3 / u ^ 2 ≤ ε * C :=
            le_of_lt (by simpa [Real.dist_eq] using hu_lim)
          rwa [abs_of_pos (by linarith : 0 < Real.log u)] at h1
        have hA_abs : |A_th u * llRatio u| =
            C * (Real.log u ^ (n - 1) / u ^ (n - 1)) * (Real.log (Real.log u) / Real.log u) := by
          dsimp [A_th, C, llRatio]
          rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity),
            div_pow, mul_pow]
          ring
        rw [Real.norm_eq_abs, abs_of_pos (by positivity), Real.norm_eq_abs, hA_abs]
        have h1 : (Real.log u / u) ^ (n + 1) ≤
            (Real.log u ^ 3 / u ^ 2) * (Real.log u ^ (n - 1) / u ^ (n - 1)) *
              (Real.log (Real.log u) / Real.log u) := by
          have hll1 : 1 ≤ Real.log (Real.log u) := hll_pos
          have hexp1 : n + 1 = (n - 1) + 2 := by omega
          have hexp2 : 3 + (n - 1) = (n + 1) + 1 := by omega
          calc
            (Real.log u / u) ^ (n + 1)
                = Real.log u ^ (n + 1) / u ^ ((n - 1) + 2) := by rw [div_pow, hexp1]
            _ ≤ (Real.log u ^ (n + 1) * Real.log (Real.log u)) /
                  (u ^ ((n - 1) + 2)) := by
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                exact le_mul_of_one_le_right (by positivity) hll1
            _ = (Real.log u ^ (3 + (n - 1)) * Real.log (Real.log u)) /
                  (u ^ 2 * u ^ (n - 1) * Real.log u) := by
                rw [hexp2, pow_add u (n - 1) 2]
                field_simp [hu_pos.ne', (by linarith : Real.log u ≠ 0)]
                ring
            _ = (Real.log u ^ 3 / u ^ 2) * (Real.log u ^ (n - 1) / u ^ (n - 1)) *
                  (Real.log (Real.log u) / Real.log u) := by
                rw [pow_add]
                ring
        calc
          (Real.log u / u) ^ (n + 1)
              ≤ (Real.log u ^ 3 / u ^ 2) * (Real.log u ^ (n - 1) / u ^ (n - 1)) *
                  (Real.log (Real.log u) / Real.log u) := h1
          _ ≤ (ε * C) * (Real.log u ^ (n - 1) / u ^ (n - 1)) *
                  (Real.log (Real.log u) / Real.log u) := by gcongr
          _ = ε * (C * (Real.log u ^ (n - 1) / u ^ (n - 1)) *
                  (Real.log (Real.log u) / Real.log u)) := by ring
      have htot := (herr_comp.trans_isLittleO herr_lo).add hscaled
      refine htot.congr' ?_ EventuallyEq.rfl
      filter_upwards with u
      ring
    -- Multiply the 3 factors: -(n - 1) + n + 1 = 2
    have hpow_d := hasLogLogAsymp_pow hasLogLogAsymp_deriv_gram (by
      filter_upwards [eventually_ge_atTop (Real.exp 8)] with u hu
      have hlogu8 : 8 ≤ Real.log u := by
        have := Real.log_le_log (Real.exp_pos 8) hu
        rwa [Real.log_exp] at this
      positivity) n
    have hprod12 := hasLogLogAsymp_mul hasymp_th_n hpow_d hA_th_ne (by
      filter_upwards [eventually_ge_atTop (Real.exp 8)] with u hu
      have hlogu8 : 8 ≤ Real.log u := by
        have := Real.log_le_log (Real.exp_pos 8) hu
        rwa [Real.log_exp] at this
      positivity)
    have hprod123 := hasLogLogAsymp_mul hprod12 hasLogLogAsymp_inv_deriv_theta (by
      filter_upwards [hA_th_ne, eventually_ge_atTop (Real.exp 8)] with u h1 hu
      have hlogu8 : 8 ≤ Real.log u := by
        have := Real.log_le_log (Real.exp_pos 8) hu
        rwa [Real.log_exp] at this
      positivity) (by
      filter_upwards [eventually_ge_atTop (Real.exp 8)] with u hu
      have hlogu8 : 8 ≤ Real.log u := by
        have := Real.log_le_log (Real.exp_pos 8) hu
        rwa [Real.log_exp] at this
      positivity)
    have hmain_asymp : HasLogLogAsymp
        (fun u : ℝ ↦ (-iteratedDeriv n RiemannSiegel.theta (gram u) * deriv gram u ^ n) *
          (deriv RiemannSiegel.theta (gram u))⁻¹)
        (gramLeading n) 2 := by
      refine hprod123.congr' ?_ ?_
      · filter_upwards [eventually_ge_atTop (Real.exp 8)] with u hu
        have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 8) hu
        have hlogu8 : 8 ≤ Real.log u := by
          have := Real.log_le_log (Real.exp_pos 8) hu
          rwa [Real.log_exp] at this
        have hcoef : -(n - 1 : ℝ) + (n : ℝ) * 1 + 1 = 2 := by ring
        have hA_eq : A_th u * (2 * Real.pi / Real.log u) ^ n * (2 / Real.log u) =
            gramLeading n u := by
          dsimp [A_th]
          rw [gramLeading_def, div_pow, div_pow, mul_pow]
          have hpow_pi : (2 * Real.pi) ^ n = (2 * Real.pi) ^ (n - 1) * (2 * Real.pi) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
          have hpow_log : Real.log u ^ n = Real.log u ^ (n - 1) * Real.log u := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
          rw [hpow_pi, hpow_log]
          field_simp [hu_pos.ne', (by linarith : Real.log u ≠ 0), Real.pi_ne_zero]
        rw [hcoef, hA_eq]
      · filter_upwards [eventually_ge_atTop (Real.exp 8)] with u hu
        have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 8) hu
        have hlogu8 : 8 ≤ Real.log u := by
          have := Real.log_le_log (Real.exp_pos 8) hu
          rwa [Real.log_exp] at this
        have hA_eq : A_th u * (2 * Real.pi / Real.log u) ^ n * (2 / Real.log u) =
            gramLeading n u := by
          dsimp [A_th]
          rw [gramLeading_def, div_pow, div_pow, mul_pow]
          have hpow_pi : (2 * Real.pi) ^ n = (2 * Real.pi) ^ (n - 1) * (2 * Real.pi) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
          have hpow_log : Real.log u ^ n = Real.log u ^ (n - 1) * Real.log u := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
          rw [hpow_pi, hpow_log]
          field_simp [hu_pos.ne', (by linarith : Real.log u ≠ 0), Real.pi_ne_zero]
        rw [hA_eq]
    -- Residual error from middle Faà di Bruno terms: O(1 / (u^{n-1} log^3 u))
    have hres_bigO : (fun u : ℝ ↦
        iteratedDeriv n gram u -
          (-iteratedDeriv n RiemannSiegel.theta (gram u) * deriv gram u ^ n) *
            (deriv RiemannSiegel.theta (gram u))⁻¹) =O[atTop]
        (fun u : ℝ ↦ 1 / (u ^ (n - 1) * Real.log u ^ 3)) := by
      have hinv_th_bigO : (fun u : ℝ ↦ (deriv RiemannSiegel.theta (gram u))⁻¹) =O[atTop]
          (fun u : ℝ ↦ (Real.log u)⁻¹) := by
        have h1 : (fun u : ℝ ↦ (2 / Real.log u) * (1 + 1 * llRatio u)) =O[atTop]
            (fun u : ℝ ↦ (Real.log u)⁻¹) := by
          rw [isBigO_iff]
          refine ⟨4, ?_⟩
          filter_upwards [eventually_ge_atTop (Real.exp 8)] with u hu
          have hlogu8 : 8 ≤ Real.log u := by
            have := Real.log_le_log (Real.exp_pos 8) hu
            rwa [Real.log_exp] at this
          have hlog_pos : 0 < Real.log u := by linarith
          have hll : |llRatio u| ≤ 1 := by
            dsimp [llRatio]
            rw [abs_div, abs_of_pos (Real.log_pos (by linarith)), abs_of_pos hlog_pos,
              div_le_one hlog_pos]
            have := Real.log_le_sub_one_of_pos hlog_pos
            linarith
          obtain ⟨hll1, _⟩ := abs_le.mp hll
          have h1ll : 0 ≤ 1 + llRatio u := by linarith
          have hpos1 : 0 < 2 / Real.log u := div_pos (by positivity) hlog_pos
          have hpos2 : 0 < (Real.log u)⁻¹ := inv_pos.mpr hlog_pos
          rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_mul,
            abs_of_pos hpos1, abs_of_pos hpos2, abs_of_nonneg h1ll, div_eq_mul_inv]
          nlinarith [inv_nonneg.mpr hlog_pos.le]
        have h2 : (fun u : ℝ ↦ (2 / Real.log u) * llRatio u) =O[atTop]
            (fun u : ℝ ↦ (Real.log u)⁻¹) := by
          have hmul := (isBigO_refl (fun u : ℝ ↦ 2 / Real.log u) atTop).mul_isLittleO
            isLittleO_llRatio_one
          have hscale : (fun u : ℝ ↦ (2 / Real.log u) * 1) =O[atTop]
              (fun u : ℝ ↦ (Real.log u)⁻¹) := by
            rw [isBigO_iff]
            refine ⟨2, ?_⟩
            filter_upwards [eventually_ge_atTop (Real.exp 8)] with u hu
            have hlogu8 : 8 ≤ Real.log u := by
              have := Real.log_le_log (Real.exp_pos 8) hu
              rwa [Real.log_exp] at this
            have hlog_pos : 0 < Real.log u := by linarith
            rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_one, div_eq_mul_inv, abs_mul,
              abs_of_pos (by positivity), abs_of_pos (inv_pos.mpr hlog_pos)]
          exact hmul.isBigO.trans hscale
        have hadd := (hasLogLogAsymp_inv_deriv_theta.trans_isBigO h2).isBigO.add h1
        refine hadd.congr' ?_ EventuallyEq.rfl
        filter_upwards with u; ring
      have hmid_th := (hmid_bigO.mul hinv_th_bigO).neg_left
      refine hmid_th.congr' ?_ ?_
      · filter_upwards [eventually_gt_atTop gramThreshold] with u hu
        have hd_pos : 0 < deriv RiemannSiegel.theta (gram u) :=
          deriv_theta_pos_of_seven_le (gram_mem_Ici (le_of_lt hu))
        have hfaa_u := hfaa u hu
        have hsolve : iteratedDeriv n gram u =
            ((-iteratedDeriv n RiemannSiegel.theta (gram u) * deriv gram u ^ n) -
              ∑ c ∈ Finset.univ.filter fun c : OrderedFinpartition n ↦
                2 ≤ c.length ∧ c.length < n,
                iteratedDeriv c.length RiemannSiegel.theta (gram u) *
                  ∏ j, iteratedDeriv (c.partSize j) gram u) *
              (deriv RiemannSiegel.theta (gram u))⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ hd_pos.ne']
          linarith
        rw [hsolve]
        ring
      · filter_upwards with u
        rw [pow_succ]
        field_simp
    have hres_lo : (fun u : ℝ ↦ 1 / (u ^ (n - 1) * Real.log u ^ 3)) =o[atTop]
        (fun u : ℝ ↦ gramLeading n u * llRatio u) := by
      rw [isLittleO_iff]
      intro ε hε
      have ht_ll : Tendsto (fun u : ℝ ↦ Real.log (Real.log u)) atTop atTop :=
        Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
      let C : ℝ := 2 * Real.pi * ((n - 2).factorial : ℝ)
      have hC_pos : 0 < C := by
        have : 0 < ((n - 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        dsimp [C]; positivity
      filter_upwards [ht_ll.eventually_ge_atTop (1 / (ε * C)),
        eventually_ge_atTop (Real.exp 8)] with u hll hu
      have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 8) hu
      have hlogu8 : 8 ≤ Real.log u := by
        have := Real.log_le_log (Real.exp_pos 8) hu
        rwa [Real.log_exp] at this
      have hll_pos : 0 < Real.log (Real.log u) := lt_of_lt_of_le (by positivity) hll
      have hgl_abs : |gramLeading n u * llRatio u| =
          (C * Real.log (Real.log u)) / (u ^ (n - 1) * Real.log u ^ 3) := by
        dsimp [C, llRatio]
        rw [gramLeading_def, abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_of_pos (by positivity), abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_pos (by positivity), abs_of_pos (div_pos hll_pos (by linarith))]
        ring
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), Real.norm_eq_abs, hgl_abs,
        ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h2 := (div_le_iff₀' (mul_pos hε hC_pos)).mp hll
      linarith
    have hfinal := (hres_bigO.trans_isLittleO hres_lo).add hmain_asymp
    refine hfinal.congr' ?_ ?_
    · filter_upwards with u
      dsimp [llRatio]
      ring
    · filter_upwards with u
      dsimp [llRatio]

/-- Unified $O$-bound $t_u^{(k)} = O\big(u^{-(k-1)} (\log u)^{-\min(k, 2)}\big)$
for all $k \ge 1$. -/
theorem isBigO_iteratedDeriv_gram {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k gram =O[atTop]
      (fun u : ℝ ↦ 1 / (u ^ (k - 1) * Real.log u ^ (if k = 1 then 1 else 2))) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine deriv_gram_isBigO.congr' ?_ ?_
    · filter_upwards with u; rw [iteratedDeriv_one]
    · filter_upwards with u; simp
  · have hth := isLittleO_iteratedDeriv_gram_sub hk2
    have hlead : (fun u : ℝ ↦ gramLeading k u *
        (1 + 2 * (Real.log (Real.log u) / Real.log u))) =O[atTop]
        (fun u : ℝ ↦ 1 / (u ^ (k - 1) * Real.log u ^ 2)) := by
      rw [isBigO_iff]
      refine ⟨6 * Real.pi * ((k - 2).factorial : ℝ), ?_⟩
      filter_upwards [eventually_ge_atTop (Real.exp 8)] with u hu
      have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 8) hu
      have hlogu8 : 8 ≤ Real.log u := by
        have := Real.log_le_log (Real.exp_pos 8) hu
        rwa [Real.log_exp] at this
      have hll_pos : 0 < Real.log (Real.log u) := Real.log_pos (by linarith)
      have h1ll_nn : 0 ≤ 1 + 2 * (Real.log (Real.log u) / Real.log u) := by positivity
      have h1ll_le : 1 + 2 * Real.log (Real.log u) / Real.log u ≤ 3 := by
        have hle1 : 2 * Real.log (Real.log u) / Real.log u ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log u)
          linarith
        linarith
      have hden_pos : 0 < u ^ (k - 1) * Real.log u ^ 2 := by positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs, gramLeading_def, abs_mul, abs_div, abs_mul,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.pi),
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hden_pos,
        abs_of_nonneg h1ll_nn, abs_of_pos (one_div_pos.mpr hden_pos),
        ← mul_div_assoc, div_mul_eq_mul_div, one_div, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      calc
        2 * Real.pi * ((k - 2).factorial : ℝ) *
            (1 + 2 * Real.log (Real.log u) / Real.log u)
            ≤ 2 * Real.pi * ((k - 2).factorial : ℝ) * 3 := by gcongr
        _ = 6 * Real.pi * ((k - 2).factorial : ℝ) := by ring
    have herr : (fun u : ℝ ↦ gramLeading k u * (Real.log (Real.log u) / Real.log u)) =O[atTop]
        (fun u : ℝ ↦ 1 / (u ^ (k - 1) * Real.log u ^ 2)) := by
      have hmul := ((isBigO_refl (gramLeading k) atTop).mul_isLittleO isLittleO_llRatio_one).isBigO
      have hgl : gramLeading k =O[atTop] (fun u : ℝ ↦ 1 / (u ^ (k - 1) * Real.log u ^ 2)) := by
        rw [isBigO_iff]
        refine ⟨2 * Real.pi * ((k - 2).factorial : ℝ), ?_⟩
        filter_upwards [eventually_ge_atTop (Real.exp 8)] with u hu
        have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 8) hu
        have hlogu8 : 8 ≤ Real.log u := by
          have := Real.log_le_log (Real.exp_pos 8) hu
          rwa [Real.log_exp] at this
        have hden_pos : 0 < u ^ (k - 1) * Real.log u ^ 2 := by positivity
        rw [Real.norm_eq_abs, Real.norm_eq_abs, gramLeading_def, abs_div, abs_mul, abs_mul,
          abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (by positivity : 0 < 2 * Real.pi),
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hden_pos, abs_of_pos (by positivity),
          ← mul_div_assoc, mul_one]
      exact (hmul.congr' EventuallyEq.rfl
        (EventuallyEq.of_eq (funext fun u ↦ mul_one (gramLeading k u)))).trans hgl
    have htot := (hth.trans_isBigO herr).isBigO.add hlead
    refine htot.congr' ?_ ?_
    · filter_upwards with u; ring
    · filter_upwards with u; simp [show k ≠ 1 by omega]

/-- $t_u^n$ is $C^\infty$ on $(u_0, \infty)$ for every $n \in \mathbb{N}$. -/
theorem contDiffOn_gram_pow (n : ℕ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u : ℝ ↦ gram u ^ n) (Ioi gramThreshold) :=
  contDiffOn_gram.pow n

end

end Papers.arxiv_2610_17349
