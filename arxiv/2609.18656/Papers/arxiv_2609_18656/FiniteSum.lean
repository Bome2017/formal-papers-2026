module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Zechao Li, Lijun Zhang,
"Revisiting Distributed Sign-Based Variance Reduction", arXiv:2609.18656 (v1),
https://arxiv.org/abs/2609.18656v1. Original paper copyright (c) 2026 Wei Jiang, Zechao Li, Lijun
Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2609_18656/README.md.
-/

public import Papers.arxiv_2609_18656.ProductMoments

/-!
# Periodic-Refresh Sign Variance Reduction for Finite-Sum Problems (DVR-Sign-FS)

Formalization of Section 5.1 and Appendices C.1–C.3 of *Revisiting Distributed Sign-Based Variance
Reduction* (Wei Jiang, Zechao Li, Lijun Zhang, `arXiv:2609.18656v1`), using only standard Lean
axioms: exact component-gradient counts, the genuine recursive product-space execution of
Algorithm 2
(DVR-Sign-FS, Eq. (32) `\label{eq:fs-recursion}`), Lemma C.1 (`\label{lemma:fs-tracking}`,
Eq. (C.3) `\label{eq:fs-local-error}`), Theorem 6 (`\label{thm:fs-master}`, Eqs. (33)–(35)),
Corollary 7 (`\label{cor:fs-complexity-l1}`, Eqs. (36)–(37), using Eq. (C.5)
`\label{eq:fs-tuning-bounds}`), the worker-scaling remark $n \le O(a m)$, and concrete
heterogeneous randomized non-vacuity witnesses.

## Source correspondence

* `main_finite_sum.tex`: Section 5, Eq. (32), Algorithm 2 (DVR-Sign-FS), Section 5.1, Theorem 6
  (`\label{thm:fs-master}`, Eqs. (33)–(35)), Corollary 7 (`\label{cor:fs-complexity-l1}`,
  Eqs. (36)–(37)), and the post-corollary remark on worker scaling $n \le O(a m)$.
* `finite_sum_proofs.tex`: Appendix C.1 exact gradient counts
  (Eqs. (C.1)–(C.2)),
  Appendix C.2 Lemma C.1 (`\label{lemma:fs-tracking}`, Eq. (C.3) `\label{eq:fs-local-error}`),
  and Appendix C.3 proof of Theorem 6 and Corollary 7 (including Eq. (C.5)
  `\label{eq:fs-tuning-bounds}`).

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2609_18656

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### Exact Refresh and Component-Gradient Evaluation Counts (Eqs. (C.1)–(C.2)) -/
/-- Number of full-gradient refresh checkpoints $r = 1 + \lfloor (K - 1) / q \rfloor$. -/
def dvrFsRefreshCount (K q : ℕ) : ℕ := 1 + (K - 1) / q
/-- Defining formula for `dvrFsRefreshCount`. -/
theorem dvrFsRefreshCount_def (K q : ℕ) : dvrFsRefreshCount K q = 1 + (K - 1) / q := by rfl
/-- The refresh count `dvrFsRefreshCount K q` is always at least `1`. -/
theorem dvrFsRefreshCount_ge_one (K q : ℕ) : 1 ≤ dvrFsRefreshCount K q := by
  rw [dvrFsRefreshCount_def]; exact Nat.le_add_right 1 _
/-- Division identity $1 + \lfloor (K - 1) / q \rfloor = \lfloor (K + q - 1) / q \rfloor$. -/
theorem dvrFsRefreshCount_eq_div {K q : ℕ} (hK : 1 ≤ K) (hq : 1 ≤ q) :
    dvrFsRefreshCount K q = (K + q - 1) / q := by
  rw [dvrFsRefreshCount_def, show K + q - 1 = (K - 1) + q by omega,
    Nat.add_div_right (K - 1) (by omega), add_comm]
/-- Ceiling identity $1 + \lfloor (K - 1) / q \rfloor = \lceil K / q \rceil$. -/
theorem dvrFsRefreshCount_eq_ceil {K q : ℕ} (hK : 1 ≤ K) (hq : 1 ≤ q) :
    dvrFsRefreshCount K q = Nat.ceil ((K : ℝ) / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  let r : ℕ := (K - 1) / q
  have hr_lo : r * q < K := by have h1 : r * q ≤ K - 1 := Nat.div_mul_le_self (K - 1) q; omega
  have hr_hi : K ≤ (1 + r) * q := by
    have h2 : q * r + (K - 1) % q = K - 1 := Nat.div_add_mod (K - 1) q
    have h3 : (K - 1) % q < q := Nat.mod_lt (K - 1) (by omega)
    have h4 : q * r = r * q := mul_comm q r
    have h5 : (1 + r) * q = r * q + q := by ring
    omega
  have hlt : (r : ℝ) < (K : ℝ) / (q : ℝ) := by rw [lt_div_iff₀ hq_pos]; exact_mod_cast hr_lo
  have hle : (K : ℝ) / (q : ℝ) ≤ ((1 + r : ℕ) : ℝ) := by
    rw [div_le_iff₀ hq_pos]; exact_mod_cast hr_hi
  rw [dvrFsRefreshCount_def]
  exact le_antisymm (by rw [add_comm 1 r]; exact Nat.succ_le_of_lt (Nat.lt_ceil.2 hlt))
    (Nat.ceil_le.2 hle)
/-- For $1 \le K$, the number of refresh checkpoints is at most $K$. -/
theorem dvrFsRefreshCount_le_K {K : ℕ} (hK : 1 ≤ K) (q : ℕ) : dvrFsRefreshCount K q ≤ K := by
  rw [dvrFsRefreshCount_def]; have := Nat.div_le_self (K - 1) q; omega
/-- Real upper bound $r \le 1 + K / q$ on the refresh count for $1 \le K$ and $1 \le q$. -/
theorem dvrFsRefreshCount_cast_le {K q : ℕ} (hK : 1 ≤ K) (hq : 1 ≤ q) :
    (dvrFsRefreshCount K q : ℝ) ≤ 1 + (K : ℝ) / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  have hmul : (((K - 1) / q : ℕ) : ℝ) * (q : ℝ) ≤ (K : ℝ) := by
    have h2 : ((((K - 1) / q) * q : ℕ) : ℝ) ≤ ((K - 1 : ℕ) : ℝ) :=
      Nat.cast_le.2 (Nat.div_mul_le_self (K - 1) q)
    rw [Nat.cast_mul, Nat.cast_sub hK, Nat.cast_one] at h2; linarith
  rw [dvrFsRefreshCount_def, Nat.cast_add, Nat.cast_one]; linarith [(le_div_iff₀ hq_pos).2 hmul]
/-- Total component-gradient evaluations $N_{\mathrm{grad}} = n m r + 2 n (K - r)$
(Eq. (C.1)). -/
def dvrFsGradCount (n m K q : ℕ) : ℕ :=
  n * m * dvrFsRefreshCount K q + 2 * n * (K - dvrFsRefreshCount K q)
/-- Defining formula for `dvrFsGradCount`. -/
theorem dvrFsGradCount_def (n m K q : ℕ) : dvrFsGradCount n m K q =
    n * m * dvrFsRefreshCount K q + 2 * n * (K - dvrFsRefreshCount K q) := by rfl
/-- Per-worker component-gradient evaluations $N_{\mathrm{grad}, j} = m r + 2 (K - r)$
(Eq. (C.1)). -/
def dvrFsWorkerGradCount (m K q : ℕ) : ℕ :=
  m * dvrFsRefreshCount K q + 2 * (K - dvrFsRefreshCount K q)
/-- Defining formula for `dvrFsWorkerGradCount`. -/
theorem dvrFsWorkerGradCount_def (m K q : ℕ) : dvrFsWorkerGradCount m K q =
    m * dvrFsRefreshCount K q + 2 * (K - dvrFsRefreshCount K q) := by rfl
/-- Total component-gradient count equals $n$ times the per-worker count. -/
theorem dvrFsGradCount_eq_mul_worker (n m K q : ℕ) :
    dvrFsGradCount n m K q = n * dvrFsWorkerGradCount m K q := by
  rw [dvrFsGradCount_def, dvrFsWorkerGradCount_def]; ring
/-- Exact refresh-count correspondence for Algorithm 2 (`dvrSignFsState` and `dvrQFsState`):
the number of steps $t \in \{0, \ldots, K - 1\}$ satisfying the refresh predicate `t % q = 0`
equals `dvrFsRefreshCount K q`. -/
theorem card_filter_range_mod_eq_zero {K q : ℕ} (hK : 1 ≤ K) (hq : 1 ≤ q) :
    ((Finset.range K).filter (fun t ↦ t % q = 0)).card = dvrFsRefreshCount K q := by
  have hcard :
      (Finset.range (1 + (K - 1) / q)).card =
        ((Finset.range K).filter (fun t ↦ t % q = 0)).card := by
    refine Finset.card_bij (fun k _ ↦ k * q) ?_ ?_ ?_
    · intro k hk
      have hk_le : k ≤ (K - 1) / q := Nat.lt_succ_iff.1 (by simpa [add_comm] using hk)
      have hmul : k * q ≤ K - 1 :=
        (Nat.mul_le_mul_right q hk_le).trans (Nat.div_mul_le_self (K - 1) q)
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Nat.mul_mod_left k q⟩
    · intro k₁ _ k₂ _ heq
      exact Nat.eq_of_mul_eq_mul_right (by omega) heq
    · intro t ht
      rcases Finset.mem_filter.1 ht with ⟨htK, hmod⟩
      have ht_lt : t < K := Finset.mem_range.1 htK
      refine ⟨t / q, Finset.mem_range.2 ?_, ?_⟩
      · have hdiv : t / q ≤ (K - 1) / q := Nat.div_le_div_right (by omega)
        omega
      · have hdivmod : q * (t / q) + t % q = t := Nat.div_add_mod t q
        rw [hmod, add_zero, mul_comm] at hdivmod
        exact hdivmod
  rw [← hcard, Finset.card_range, dvrFsRefreshCount_def]
/-- Exact step-by-step component-gradient count correspondence for Algorithm 2 (`dvrSignFsState`
and `dvrQFsState`): summing the per-step gradient evaluations (`n * m` at refresh steps `t % q = 0`
and `2 * n` at ordinary steps `t % q ≠ 0`) over $t \in \{0, \ldots, K - 1\}$ equals
`dvrFsGradCount n m K q` (Eq. (C.1)). -/
theorem sum_fsStepGradCost_eq_dvrFsGradCount {n m K q : ℕ} (hK : 1 ≤ K) (hq : 1 ≤ q) :
    (∑ t ∈ Finset.range K, if t % q = 0 then n * m else 2 * n) = dvrFsGradCount n m K q := by
  have hsplit := Finset.sum_ite (s := Finset.range K) (p := fun t ↦ t % q = 0)
    (fun _ ↦ n * m) (fun _ ↦ 2 * n)
  have hr : ((Finset.range K).filter (fun t ↦ t % q = 0)).card = dvrFsRefreshCount K q :=
    card_filter_range_mod_eq_zero hK hq
  have hcomp :
      ((Finset.range K).filter (fun t ↦ t % q = 0)).card +
        ((Finset.range K).filter (fun t ↦ ¬(t % q = 0))).card = K := by
    simpa [Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range K) (fun t ↦ t % q = 0)
  have hnot :
      ((Finset.range K).filter (fun t ↦ ¬(t % q = 0))).card = K - dvrFsRefreshCount K q := by
    omega
  rw [hsplit, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hr, hnot,
    dvrFsGradCount_def]
  ring
/-- Cost upper bound $N_{\mathrm{grad}} \le n m + 3 n K$ for refresh period $q = m$
(Eq. (C.2)). -/
theorem dvrFsGradCount_le {n m K : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) :
    (dvrFsGradCount n m K m : ℝ) ≤ (n * m : ℝ) + 3 * (n : ℝ) * (K : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hsub : ((K - dvrFsRefreshCount K m : ℕ) : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast Nat.sub_le K (dvrFsRefreshCount K m)
  rw [dvrFsGradCount_def]; push_cast
  have h1 := mul_le_mul_of_nonneg_left (dvrFsRefreshCount_cast_le hK hm)
    (by positivity : (0 : ℝ) ≤ (n * m : ℝ))
  have h2 := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
  have h3 : (n * m : ℝ) * (1 + (K : ℝ) / (m : ℝ)) = (n * m : ℝ) + (n : ℝ) * (K : ℝ) := by
    rw [mul_add, mul_one, mul_assoc, mul_div_cancel₀ _ hm_pos.ne']
  linarith

/-! ### Recursive Product-Space Execution of DVR-Sign-FS -/
section RecursiveAlgorithm
universe u

/-- Product history space after `t` transitions of DVR-Sign-FS. -/
abbrev DvrSignFsHist (n m : ℕ) (Ψ : Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | t + 1 => DvrSignFsHist n m Ψ t × FsStepSample n m Ψ
/-- Canonical product measurable-space structure on `DvrSignFsHist n m Ψ t`. -/
instance instMeasurableSpaceDvrSignFsHist (n m : ℕ) (Ψ : Type u) [MeasurableSpace Ψ] :
    (t : ℕ) → MeasurableSpace (DvrSignFsHist n m Ψ t)
  | 0 => inferInstanceAs (MeasurableSpace PUnit.{u + 1})
  | t + 1 => @Prod.instMeasurableSpace _ _ (instMeasurableSpaceDvrSignFsHist n m Ψ t) inferInstance
/-- Product probability measure on `DvrSignFsHist n m Ψ t`. -/
def dvrSignFsMeasure (n m : ℕ) {Ψ : Type u} [MeasurableSpace Ψ] (ν : Measure Ψ) :
    (t : ℕ) → Measure (DvrSignFsHist n m Ψ t)
  | 0 => Measure.dirac PUnit.unit
  | t + 1 => (dvrSignFsMeasure n m ν t).prod (fsStepMeasure n m ν)
/-- At step `0`, `dvrSignFsMeasure` is `Measure.dirac PUnit.unit`. -/
@[simp, grind =] theorem dvrSignFsMeasure_zero (n m : ℕ) {Ψ : Type u}
    [MeasurableSpace Ψ] (ν : Measure Ψ) : dvrSignFsMeasure n m ν 0 = Measure.dirac PUnit.unit := by
  rfl
/-- At step `t + 1`, `dvrSignFsMeasure` is the product of step `t` with `fsStepMeasure`. -/
@[simp, grind =] theorem dvrSignFsMeasure_succ (n m : ℕ) {Ψ : Type u}
    [MeasurableSpace Ψ] (ν : Measure Ψ) (t : ℕ) : dvrSignFsMeasure n m ν (t + 1) =
    (dvrSignFsMeasure n m ν t).prod (fsStepMeasure n m ν) := by rfl
/-- `dvrSignFsMeasure n m ν t` is a probability measure whenever `ν` is a probability measure. -/
instance instIsProbabilityMeasureDvrSignFsMeasure (n m : ℕ) [NeZero m] {Ψ : Type u}
    [MeasurableSpace Ψ] (ν : Measure Ψ) [IsProbabilityMeasure ν] :
    ∀ t : ℕ, IsProbabilityMeasure (dvrSignFsMeasure n m ν t)
  | 0 => by rw [dvrSignFsMeasure_zero]; exact Measure.dirac.isProbabilityMeasure
  | t + 1 => by
    have := instIsProbabilityMeasureDvrSignFsMeasure n m ν t
    rw [dvrSignFsMeasure_succ]; exact Measure.prod.instIsProbabilityMeasure _ _
/-- Canonical prefix projection from horizon `K` history to step `t ≤ K` history. -/
def dvrSignFsProj {n m : ℕ} {Ψ : Type u} :
    ∀ {t K : ℕ}, t ≤ K → DvrSignFsHist n m Ψ K → DvrSignFsHist n m Ψ t
  | 0, 0, _, hist => hist
  | _ + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero _)
  | t, K + 1, h, hist => if heq : t = K + 1 then heq ▸ hist
    else dvrSignFsProj (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)) hist.1
/-- Prefix projection at equal horizons is the identity. -/
@[simp, grind =] theorem dvrSignFsProj_self {n m : ℕ} {Ψ : Type u} {t : ℕ}
    (hist : DvrSignFsHist n m Ψ t) : dvrSignFsProj (le_refl t) hist = hist := by
  cases t with | zero => rfl | succ k => simp [dvrSignFsProj]
/-- Prefix projection from `K + 1` to `t ≤ K` drops the last step sample. -/
@[simp, grind =] theorem dvrSignFsProj_step {n m : ℕ} {Ψ : Type u} {t K : ℕ} (h : t ≤ K)
    (hist : DvrSignFsHist n m Ψ K) (s : FsStepSample n m Ψ) :
    dvrSignFsProj (Nat.le_succ_of_le h) (hist, s) = dvrSignFsProj h hist := by
  have hne : t ≠ K + 1 := by omega
  simp [dvrSignFsProj, hne]
/-- Prefix projection `dvrSignFsProj` is measure-preserving between product history measures. -/
theorem measurePreserving_dvrSignFsProj {n m : ℕ} [NeZero m] {Ψ : Type u} [MeasurableSpace Ψ]
    (ν : Measure Ψ) [IsProbabilityMeasure ν] {t K : ℕ} (h : t ≤ K) :
    MeasurePreserving (dvrSignFsProj (n := n) (m := m) (Ψ := Ψ) h)
      (dvrSignFsMeasure n m ν K) (dvrSignFsMeasure n m ν t) := by
  induction K with
  | zero => obtain rfl : t = 0 := Nat.eq_zero_of_le_zero h; exact MeasurePreserving.id _
  | succ k ih =>
    by_cases hlt : t ≤ k
    · have hfun : dvrSignFsProj (n := n) (m := m) (Ψ := Ψ) h = dvrSignFsProj hlt ∘ Prod.fst := by
        funext ⟨hist, s⟩; exact dvrSignFsProj_step hlt hist s
      rw [hfun, dvrSignFsMeasure_succ]; exact (ih hlt).comp MeasureTheory.measurePreserving_fst
    · obtain rfl : t = k + 1 := by omega
      have hfun : dvrSignFsProj (n := n) (m := m) (Ψ := Ψ) h = id := funext dvrSignFsProj_self
      rw [hfun]; exact MeasurePreserving.id _

section StateDefs
variable {n m d : ℕ} {Ψ : Type u} (P : FiniteSumProblem n m d)
  (Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (x₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ) (q : ℕ)
/-- Joint iterate and gradient-tracker state $(x_t, z_t)$ of Algorithm 2 (DVR-Sign-FS),
implementing the periodic refresh and paired component-difference recursion
(Eq. (32)). -/
def dvrSignFsState :
    (t : ℕ) → DvrSignFsHist n m Ψ t → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0, _ => (x₁, fsGlobalGrad P.gradComp x₁)
  | t + 1, (hist, iψ) =>
    let st := dvrSignFsState t hist
    let xCurr := st.1 - η • signVec st.2
    let zCurr := if (t + 1) % q = 0 then fsGlobalGrad P.gradComp xCurr
      else st.2 + (n : ℝ)⁻¹ • ∑ j : Fin n, Q (iψ j).2 (fsPairDiff P j (iψ j).1 xCurr st.1)
    (xCurr, zCurr)
/-- Iterate $x_t$ of DVR-Sign-FS at step `t`. -/
def dvrSignFsX (t : ℕ) (hist : DvrSignFsHist n m Ψ t) : EuclideanSpace ℝ (Fin d) :=
  (dvrSignFsState P Q x₁ η q t hist).1
/-- Server gradient tracker $z_t$ of DVR-Sign-FS at step `t`. -/
def dvrSignFsZ (t : ℕ) (hist : DvrSignFsHist n m Ψ t) : EuclideanSpace ℝ (Fin d) :=
  (dvrSignFsState P Q x₁ η q t hist).2
/-- Tracking error $e_t = z_t - \nabla f(x_t)$ of DVR-Sign-FS at step `t`. -/
def dvrSignFsErr (t : ℕ) (hist : DvrSignFsHist n m Ψ t) : EuclideanSpace ℝ (Fin d) :=
  dvrSignFsZ P Q x₁ η q t hist - fsGlobalGrad P.gradComp (dvrSignFsX P Q x₁ η q t hist)
/-- Horizon-`K` lifted iterate $x_t$ on `DvrSignFsHist n m Ψ K`. -/
def dvrSignFsXAt (K : ℕ) (t : Fin K) (hist : DvrSignFsHist n m Ψ K) :
    EuclideanSpace ℝ (Fin d) := dvrSignFsX P Q x₁ η q t.1 (dvrSignFsProj (Nat.le_of_lt t.2) hist)
/-- Defining formula for `dvrSignFsX`. -/
theorem dvrSignFsX_def (t : ℕ) :
    dvrSignFsX P Q x₁ η q t = fun hist ↦ (dvrSignFsState P Q x₁ η q t hist).1 := by rfl
/-- Defining formula for `dvrSignFsZ`. -/
theorem dvrSignFsZ_def (t : ℕ) :
    dvrSignFsZ P Q x₁ η q t = fun hist ↦ (dvrSignFsState P Q x₁ η q t hist).2 := by rfl
/-- Defining formula for `dvrSignFsErr`. -/
theorem dvrSignFsErr_def (t : ℕ) : dvrSignFsErr P Q x₁ η q t = fun hist ↦
    dvrSignFsZ P Q x₁ η q t hist - fsGlobalGrad P.gradComp (dvrSignFsX P Q x₁ η q t hist) := by rfl
/-- Pointwise evaluation of `dvrSignFsErr`. -/
@[simp, grind =] theorem dvrSignFsErr_apply (t : ℕ) (hist : DvrSignFsHist n m Ψ t) :
    dvrSignFsErr P Q x₁ η q t hist =
      dvrSignFsZ P Q x₁ η q t hist - fsGlobalGrad P.gradComp (dvrSignFsX P Q x₁ η q t hist) := by
  rfl
/-- Defining formula for `dvrSignFsXAt`. -/
theorem dvrSignFsXAt_def (K : ℕ) (t : Fin K) : dvrSignFsXAt P Q x₁ η q K t = fun hist ↦
    dvrSignFsX P Q x₁ η q t.1 (dvrSignFsProj (Nat.le_of_lt t.2) hist) := by rfl
/-- Pointwise evaluation of `dvrSignFsXAt`. -/
@[simp, grind =] theorem dvrSignFsXAt_apply (K : ℕ) (t : Fin K) (hist : DvrSignFsHist n m Ψ K) :
    dvrSignFsXAt P Q x₁ η q K t hist =
      dvrSignFsX P Q x₁ η q t.1 (dvrSignFsProj (Nat.le_of_lt t.2) hist) := by rfl
/-- Initial iterate `dvrSignFsX` at step `0` equals `x₁`. -/
@[simp, grind =] theorem dvrSignFsX_zero (hist : DvrSignFsHist n m Ψ 0) :
    dvrSignFsX P Q x₁ η q 0 hist = x₁ := by rfl
/-- Initial tracker `dvrSignFsZ` at step `0` equals the exact gradient at `x₁`. -/
@[simp, grind =] theorem dvrSignFsZ_zero (hist : DvrSignFsHist n m Ψ 0) :
    dvrSignFsZ P Q x₁ η q 0 hist = fsGlobalGrad P.gradComp x₁ := by rfl
/-- Deterministic sign update $x_{t+1} = x_t - \eta\,\mathrm{Sign}(z_t)$ of DVR-Sign-FS. -/
@[simp, grind =] theorem dvrSignFsX_succ (t : ℕ) (hist : DvrSignFsHist n m Ψ t)
    (s : FsStepSample n m Ψ) : dvrSignFsX P Q x₁ η q (t + 1) (hist, s) =
      dvrSignFsX P Q x₁ η q t hist - η • signVec (dvrSignFsZ P Q x₁ η q t hist) := by rfl
/-- Tracker value at a refresh step `(t + 1) % q = 0`. -/
theorem dvrSignFsZ_succ_of_mod_eq_zero {t : ℕ} (ht : (t + 1) % q = 0)
    (hist : DvrSignFsHist n m Ψ t) (s : FsStepSample n m Ψ) :
    dvrSignFsZ P Q x₁ η q (t + 1) (hist, s) =
      fsGlobalGrad P.gradComp (dvrSignFsX P Q x₁ η q (t + 1) (hist, s)) := by
  simp [dvrSignFsZ, dvrSignFsX, dvrSignFsState, ht]
/-- Tracker update at an ordinary step `(t + 1) % q ≠ 0`. -/
theorem dvrSignFsZ_succ_of_mod_ne_zero {t : ℕ} (ht : (t + 1) % q ≠ 0)
    (hist : DvrSignFsHist n m Ψ t) (s : FsStepSample n m Ψ) :
    dvrSignFsZ P Q x₁ η q (t + 1) (hist, s) = dvrSignFsZ P Q x₁ η q t hist +
      (n : ℝ)⁻¹ • ∑ j : Fin n, Q (s j).2 (fsPairDiff P j (s j).1
        (dvrSignFsX P Q x₁ η q (t + 1) (hist, s)) (dvrSignFsX P Q x₁ η q t hist)) := by
  simp [dvrSignFsZ, dvrSignFsX, dvrSignFsState, ht]
/-- At any refresh step `t % q = 0`, the tracking error vanishes pointwise. -/
theorem dvrSignFsErr_eq_zero_of_mod_eq_zero {t : ℕ} (ht : t % q = 0)
    (hist : DvrSignFsHist n m Ψ t) : dvrSignFsErr P Q x₁ η q t hist = 0 := by
  cases t with
  | zero => simp [dvrSignFsErr_apply]
  | succ k =>
    rcases hist with ⟨h0, s⟩
    rw [dvrSignFsErr_apply, dvrSignFsZ_succ_of_mod_eq_zero P Q x₁ η q ht h0 s, sub_self]
/-- Pointwise squared step length $\|x_{t+1} - x_t\|_2^2 = \eta^2 d$ for DVR-Sign-FS. -/
theorem norm_dvrSignFsX_succ_sub_sq (t : ℕ) (hist : DvrSignFsHist n m Ψ t)
    (s : FsStepSample n m Ψ) :
    ‖dvrSignFsX P Q x₁ η q (t + 1) (hist, s) - dvrSignFsX P Q x₁ η q t hist‖ ^ 2 =
      η ^ 2 * (d : ℝ) := by
  rw [dvrSignFsX_succ, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, norm_signVec_sq]
end StateDefs

section MemLpRecursion
variable {n m d : ℕ} [NeZero n] [NeZero m] {Ψ : Type u} [MeasurableSpace Ψ]
  {ν : Measure Ψ} [IsProbabilityMeasure ν]
  {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω : ℝ}

private lemma memLp_dvrSignFsX_and_Z (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ) (q t : ℕ) :
    MemLp (dvrSignFsX P Q x₁ η q t) 2 (dvrSignFsMeasure n m ν t) ∧
      MemLp (dvrSignFsZ P Q x₁ η q t) 2 (dvrSignFsMeasure n m ν t) := by
  induction t with
  | zero => rw [dvrSignFsMeasure_zero]; exact ⟨memLp_const x₁, memLp_const _⟩
  | succ k ih =>
    rcases ih with ⟨hx, hz⟩
    let xNext : DvrSignFsHist n m Ψ k → EuclideanSpace ℝ (Fin d) :=
      fun hist ↦ dvrSignFsX P Q x₁ η q k hist - η • signVec (dvrSignFsZ P Q x₁ η q k hist)
    have hxNext : MemLp xNext 2 (dvrSignFsMeasure n m ν k) :=
      hx.sub ((memLp_signVec_comp hz).const_smul η)
    have hx_succ : MemLp (dvrSignFsX P Q x₁ η q (k + 1)) 2 (dvrSignFsMeasure n m ν (k + 1)) := by
      rw [dvrSignFsMeasure_succ]; exact hxNext.comp_fst (fsStepMeasure n m ν)
    refine ⟨hx_succ, ?_⟩
    by_cases hmod : (k + 1) % q = 0
    · have hz_eq : dvrSignFsZ P Q x₁ η q (k + 1) =
          fun p ↦ fsGlobalGrad P.gradComp (dvrSignFsX P Q x₁ η q (k + 1) p) :=
        funext fun ⟨hist, s⟩ ↦ dvrSignFsZ_succ_of_mod_eq_zero P Q x₁ η q hmod hist s
      rw [hz_eq, dvrSignFsMeasure_succ]; rw [dvrSignFsMeasure_succ] at hx_succ
      exact memLp_grad_of_hasLipschitzGrad P.hasLipschitzGrad_global hx_succ
    · have hz_eq : dvrSignFsZ P Q x₁ η q (k + 1) =
          fun p : DvrSignFsHist n m Ψ k × FsStepSample n m Ψ ↦
            dvrSignFsZ P Q x₁ η q k p.1 + (n : ℝ)⁻¹ • ∑ j : Fin n, Q (p.2 j).2
              (fsPairDiff P j (p.2 j).1 (xNext p.1) (dvrSignFsX P Q x₁ η q k p.1)) :=
        funext fun ⟨hist, s⟩ ↦ dvrSignFsZ_succ_of_mod_ne_zero P Q x₁ η q hmod hist s
      rw [hz_eq, dvrSignFsMeasure_succ]
      exact memLp_prod_fs_tracker_step P hQ hQ_meas hx hxNext hz

/-- The iterate `dvrSignFsX` lies in $L^2$ under `dvrSignFsMeasure` at every step `t`. -/
theorem memLp_dvrSignFsX (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (x₁ : EuclideanSpace ℝ (Fin d))
    (η : ℝ) (q t : ℕ) : MemLp (dvrSignFsX P Q x₁ η q t) 2 (dvrSignFsMeasure n m ν t) :=
  (memLp_dvrSignFsX_and_Z P hQ hQ_meas x₁ η q t).1
/-- The tracker `dvrSignFsZ` lies in $L^2$ under `dvrSignFsMeasure` at every step `t`. -/
theorem memLp_dvrSignFsZ (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (x₁ : EuclideanSpace ℝ (Fin d))
    (η : ℝ) (q t : ℕ) : MemLp (dvrSignFsZ P Q x₁ η q t) 2 (dvrSignFsMeasure n m ν t) :=
  (memLp_dvrSignFsX_and_Z P hQ hQ_meas x₁ η q t).2
/-- The tracking error `dvrSignFsErr` lies in $L^2$ under `dvrSignFsMeasure` at every step `t`. -/
theorem memLp_dvrSignFsErr (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (x₁ : EuclideanSpace ℝ (Fin d))
    (η : ℝ) (q t : ℕ) : MemLp (dvrSignFsErr P Q x₁ η q t) 2 (dvrSignFsMeasure n m ν t) := by
  rw [dvrSignFsErr_def]
  exact (memLp_dvrSignFsZ P hQ hQ_meas x₁ η q t).sub (memLp_grad_of_hasLipschitzGrad
    P.hasLipschitzGrad_global (memLp_dvrSignFsX P hQ hQ_meas x₁ η q t))
end MemLpRecursion
end RecursiveAlgorithm

/-! ### Inter-Refresh Tracking Error Analysis -/
/-- General inter-refresh recursion on `[k * q, k * q + q)`. -/
theorem dvrFs_local_error_le {E M : ℕ → ℝ} {a L : ℝ} {n q k t : ℕ}
    (hreset : ∀ s, s % q = 0 → E s = 0)
    (hstep : ∀ s, (s + 1) % q ≠ 0 → E (s + 1) ≤ E s + (a * L ^ 2 / (n : ℝ)) * M s)
    (hlo : k * q ≤ t) (hhi : t < k * q + q) :
    E t ≤ (a * L ^ 2 / (n : ℝ)) * ∑ s ∈ Finset.Ico (k * q) t, M s := by
  induction t with
  | zero =>
    rw [show k * q = 0 by omega, Finset.Ico_self, Finset.sum_empty, mul_zero,
      hreset 0 (Nat.zero_mod q)]
  | succ s ih =>
    rcases eq_or_lt_of_le hlo with heq | hlt
    · rw [← heq, Finset.Ico_self, Finset.sum_empty, mul_zero, hreset (k * q) (Nat.mul_mod_left k q)]
    · have hs_lo : k * q ≤ s := by omega
      have hmod : (s + 1) % q ≠ 0 := by
        rw [show s + 1 = (s + 1 - k * q) + q * k by rw [mul_comm q k]; omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
      have h1 := hstep s hmod; have h2 := ih hs_lo (by omega)
      rw [Finset.sum_Ico_succ_top hs_lo, mul_add]; linarith
/-- Inter-refresh local tracking error at arbitrary iteration `t` from `(t / q) * q`. -/
theorem dvrFs_local_error_div_le {E M : ℕ → ℝ} {a L : ℝ} {n q : ℕ} (hq : 1 ≤ q)
    (hreset : ∀ s, s % q = 0 → E s = 0)
    (hstep : ∀ s, (s + 1) % q ≠ 0 → E (s + 1) ≤ E s + (a * L ^ 2 / (n : ℝ)) * M s) (t : ℕ) :
    E t ≤ (a * L ^ 2 / (n : ℝ)) * ∑ s ∈ Finset.Ico ((t / q) * q) t, M s := by
  have hhi : t < (t / q) * q + q := by
    have h1 : t = (t / q) * q + t % q := by rw [mul_comm, Nat.div_add_mod]
    have h2 : t % q < q := Nat.mod_lt t (by omega); omega
  exact dvrFs_local_error_le hreset hstep (Nat.div_mul_le_self t q) hhi

section TrackingError
universe u
variable {n m d : ℕ} {Ψ : Type u} [MeasurableSpace Ψ] {ν : Measure Ψ}
  {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω : ℝ}
/-- At any refresh step `t % q = 0`, the expected squared tracking error of DVR-Sign-FS is `0`. -/
theorem integral_dvrSignFsErr_norm_sq_of_mod_eq_zero (P : FiniteSumProblem n m d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ) (q : ℕ) {t : ℕ} (ht : t % q = 0) :
    ∫ hist, ‖dvrSignFsErr P Q x₁ η q t hist‖ ^ 2 ∂(dvrSignFsMeasure n m ν t) = 0 := by
  have hzero : (fun hist ↦ ‖dvrSignFsErr P Q x₁ η q t hist‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
    ext hist; rw [dvrSignFsErr_eq_zero_of_mod_eq_zero P Q x₁ η q ht hist, norm_zero, sq, mul_zero]
  rw [hzero, integral_zero]

variable [NeZero n] [NeZero m] [NeZero d] [IsProbabilityMeasure ν]
/-- One-step expected squared tracking-error recursion at any ordinary step `(t + 1) % q ≠ 0`. -/
theorem integral_dvrSignFsErr_norm_sq_succ_le (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ) (q : ℕ) {t : ℕ} (ht : (t + 1) % q ≠ 0) :
    ∫ hist, ‖dvrSignFsErr P Q x₁ η q (t + 1) hist‖ ^ 2 ∂(dvrSignFsMeasure n m ν (t + 1)) ≤
      ∫ hist, ‖dvrSignFsErr P Q x₁ η q t hist‖ ^ 2 ∂(dvrSignFsMeasure n m ν t) +
        ((1 + ω) * P.L ^ 2 / (n : ℝ)) *
          ∫ p : DvrSignFsHist n m Ψ t × FsStepSample n m Ψ,
            ‖dvrSignFsX P Q x₁ η q (t + 1) p - dvrSignFsX P Q x₁ η q t p.1‖ ^ 2
            ∂(dvrSignFsMeasure n m ν (t + 1)) := by
  let x := dvrSignFsX P Q x₁ η q; let z := dvrSignFsZ P Q x₁ η q
  let xNext : DvrSignFsHist n m Ψ t → EuclideanSpace ℝ (Fin d) :=
    fun hist ↦ x t hist - η • signVec (z t hist)
  have hx := memLp_dvrSignFsX (ν := ν) P hQ hQ_meas x₁ η q t
  have hz := memLp_dvrSignFsZ (ν := ν) P hQ hQ_meas x₁ η q t
  have hxNext : MemLp xNext 2 (dvrSignFsMeasure n m ν t) :=
    hx.sub ((memLp_signVec_comp hz).const_smul η)
  have hstep := integral_prod_fs_tracking_step_le P hQ hQ_meas hx hxNext hz
  have hlhs : (fun p : DvrSignFsHist n m Ψ t × FsStepSample n m Ψ ↦
        ‖dvrSignFsErr P Q x₁ η q (t + 1) p‖ ^ 2) =
      fun p ↦ ‖(z t p.1 + (n : ℝ)⁻¹ • ∑ j : Fin n, Q (p.2 j).2
          (fsPairDiff P j (p.2 j).1 (xNext p.1) (x t p.1))) -
        fsGlobalGrad P.gradComp (xNext p.1)‖ ^ 2 := by
    funext ⟨hist, s⟩; rw [dvrSignFsErr_apply, dvrSignFsZ_succ_of_mod_ne_zero P Q x₁ η q ht]; rfl
  have hmove :
      ∫ p : DvrSignFsHist n m Ψ t × FsStepSample n m Ψ,
        ‖x (t + 1) p - x t p.1‖ ^ 2 ∂(dvrSignFsMeasure n m ν (t + 1)) =
      ∫ hist, ‖xNext hist - x t hist‖ ^ 2 ∂(dvrSignFsMeasure n m ν t) := by
    rw [dvrSignFsMeasure_succ,
      show (fun p : DvrSignFsHist n m Ψ t × FsStepSample n m Ψ ↦ ‖x (t + 1) p - x t p.1‖ ^ 2) =
        fun _ ↦ η ^ 2 * (d : ℝ) from funext fun ⟨h, s⟩ ↦
          norm_dvrSignFsX_succ_sub_sq P Q x₁ η q t h s,
      show (fun hist : DvrSignFsHist n m Ψ t ↦ ‖xNext hist - x t hist‖ ^ 2) =
        fun _ ↦ η ^ 2 * (d : ℝ) from funext fun h ↦ by
          dsimp only [xNext]; rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
            mul_pow, sq_abs, norm_signVec_sq],
      integral_const, integral_const, probReal_univ, probReal_univ]
  rw [hmove, dvrSignFsMeasure_succ, hlhs]; simpa [dvrSignFsErr_apply] using hstep

/-- Inter-refresh local tracking-error bound (Lemma C.1, Eq. (C.3))
for DVR-Sign-FS. -/
theorem lemma_fs_tracking_local (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ) {q k t : ℕ} (hlo : k * q ≤ t) (hhi : t < k * q + q) :
    ∫ hist, ‖dvrSignFsErr P Q x₁ η q t hist‖ ^ 2 ∂(dvrSignFsMeasure n m ν t) ≤
      ((1 + ω) * P.L ^ 2 / (n : ℝ)) * ∑ s ∈ Finset.Ico (k * q) t,
        ∫ p : DvrSignFsHist n m Ψ s × FsStepSample n m Ψ,
          ‖dvrSignFsX P Q x₁ η q (s + 1) p - dvrSignFsX P Q x₁ η q s p.1‖ ^ 2
          ∂(dvrSignFsMeasure n m ν (s + 1)) :=
  dvrFs_local_error_le
    (E := fun s ↦ ∫ hist, ‖dvrSignFsErr P Q x₁ η q s hist‖ ^ 2 ∂(dvrSignFsMeasure n m ν s))
    (M := fun s ↦ ∫ p : DvrSignFsHist n m Ψ s × FsStepSample n m Ψ,
      ‖dvrSignFsX P Q x₁ η q (s + 1) p - dvrSignFsX P Q x₁ η q s p.1‖ ^ 2
      ∂(dvrSignFsMeasure n m ν (s + 1)))
    (fun _ hs ↦ integral_dvrSignFsErr_norm_sq_of_mod_eq_zero P x₁ η q hs)
    (fun _ hs ↦ integral_dvrSignFsErr_norm_sq_succ_le P hQ hQ_meas x₁ η q hs) hlo hhi

/-- Uniform-in-time tracking-error bound (Theorem 6, Eq. (34), and Lemma
C.1) for DVR-Sign-FS. -/
theorem thm_fs_error (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ) (q : ℕ) [NeZero q] (t : ℕ) :
    ∫ hist, ‖dvrSignFsErr P Q x₁ η q t hist‖ ^ 2 ∂(dvrSignFsMeasure n m ν t) ≤
      (1 + ω) * P.L ^ 2 * η ^ 2 * (d : ℝ) * ((q : ℝ) - 1) / (n : ℝ) := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have ha : 0 ≤ 1 + ω := by linarith [hQ.nonneg]
  let M : ℕ → ℝ := fun s ↦ ∫ p : DvrSignFsHist n m Ψ s × FsStepSample n m Ψ,
    ‖dvrSignFsX P Q x₁ η q (s + 1) p - dvrSignFsX P Q x₁ η q s p.1‖ ^ 2
    ∂(dvrSignFsMeasure n m ν (s + 1))
  have hloc := dvrFs_local_error_div_le hq
    (E := fun s ↦ ∫ hist, ‖dvrSignFsErr P Q x₁ η q s hist‖ ^ 2 ∂(dvrSignFsMeasure n m ν s)) (M := M)
    (fun _ hs ↦ integral_dvrSignFsErr_norm_sq_of_mod_eq_zero P x₁ η q hs)
    (fun _ hs ↦ integral_dvrSignFsErr_norm_sq_succ_le P hQ hQ_meas x₁ η q hs) t
  have hM : ∀ s : ℕ, M s = η ^ 2 * (d : ℝ) := fun s ↦ by
    dsimp only [M]
    rw [dvrSignFsMeasure_succ,
      show (fun p : DvrSignFsHist n m Ψ s × FsStepSample n m Ψ ↦
          ‖dvrSignFsX P Q x₁ η q (s + 1) p - dvrSignFsX P Q x₁ η q s p.1‖ ^ 2) =
        fun _ ↦ η ^ 2 * (d : ℝ) from funext fun ⟨h, u⟩ ↦
          norm_dvrSignFsX_succ_sub_sq P Q x₁ η q s h u,
      integral_const, probReal_univ, one_smul]
  have hcard_le : t - (t / q) * q ≤ q - 1 := by
    have h1 : t = (t / q) * q + t % q := by rw [mul_comm, Nat.div_add_mod]
    have h2 : t % q < q := Nat.mod_lt t (by omega); omega
  have hcard_cast : ((t - (t / q) * q : ℕ) : ℝ) ≤ (q : ℝ) - 1 := by
    have h1 : ((t - (t / q) * q : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := Nat.cast_le.2 hcard_le
    rwa [Nat.cast_sub hq, Nat.cast_one] at h1
  have hsum_le : ∑ s ∈ Finset.Ico ((t / q) * q) t, M s ≤ ((q : ℝ) - 1) * (η ^ 2 * (d : ℝ)) := by
    rw [Finset.sum_congr rfl fun s _ ↦ hM s, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard_cast (by positivity)
  exact hloc.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring))
end TrackingError

/-! ### Master $\ell_1$ Stationarity Theorem -/
/-- Effective geometry factor $J_1 = \frac{d}{2} + 2 d \sqrt{a (q - 1) / n}$
(Eq. (33)). -/
def dvrSignFsJ1 (d n q : ℕ) (a : ℝ) : ℝ :=
  (d : ℝ) / 2 + 2 * (d : ℝ) * Real.sqrt (a * ((q : ℝ) - 1) / (n : ℝ))
/-- Defining formula for `dvrSignFsJ1`. -/
theorem dvrSignFsJ1_def (d n q : ℕ) (a : ℝ) : dvrSignFsJ1 d n q a =
    (d : ℝ) / 2 + 2 * (d : ℝ) * Real.sqrt (a * ((q : ℝ) - 1) / (n : ℝ)) := by rfl
/-- Lower bound $d / 2 \le J_1$. -/
theorem half_d_le_dvrSignFsJ1 (d n q : ℕ) (a : ℝ) : (d : ℝ) / 2 ≤ dvrSignFsJ1 d n q a := by
  rw [dvrSignFsJ1_def]
  linarith [show 0 ≤ 2 * (d : ℝ) * Real.sqrt (a * ((q : ℝ) - 1) / (n : ℝ)) by positivity]
/-- Nonnegativity of `dvrSignFsJ1`. -/
theorem dvrSignFsJ1_nonneg (d n q : ℕ) (a : ℝ) : 0 ≤ dvrSignFsJ1 d n q a :=
  (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2).trans (half_d_le_dvrSignFsJ1 d n q a)
/-- Strict positivity $0 < J_1$ for $1 \le d$. -/
theorem dvrSignFsJ1_pos {d : ℕ} (hd : 1 ≤ d) (n q : ℕ) (a : ℝ) : 0 < dvrSignFsJ1 d n q a := by
  have h1 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
  exact (by linarith : (0 : ℝ) < (d : ℝ) / 2).trans_le (half_d_le_dvrSignFsJ1 d n q a)

section MasterTheorem
universe u
variable {n m d : ℕ} [NeZero n] [NeZero m] [NeZero d] {Ψ : Type u} [MeasurableSpace Ψ]
  {ν : Measure Ψ} [IsProbabilityMeasure ν]
  {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω : ℝ}

omit [NeZero d] in
private lemma dvrSignFs_step_l1_descent_le (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 0 ≤ η) (q t : ℕ) :
    η * ∫ hist, Convex.lpNorm 1 (fsGlobalGrad P.gradComp (dvrSignFsX P Q x₁ η q t hist))
        ∂(dvrSignFsMeasure n m ν t) ≤
      (∫ hist, fsGlobalObj P.fComp (dvrSignFsX P Q x₁ η q t hist) ∂(dvrSignFsMeasure n m ν t)) -
        (∫ hist, fsGlobalObj P.fComp (dvrSignFsX P Q x₁ η q (t + 1) hist)
          ∂(dvrSignFsMeasure n m ν (t + 1))) +
        2 * η * Real.sqrt (d : ℝ) *
          (∫ hist, ‖dvrSignFsErr P Q x₁ η q t hist‖ ∂(dvrSignFsMeasure n m ν t)) +
        P.L * η ^ 2 * (d : ℝ) / 2 := by
  have hsmooth := P.hasLipschitzGrad_global
  let μt := dvrSignFsMeasure n m ν t; let x := dvrSignFsX P Q x₁ η q; let z := dvrSignFsZ P Q x₁ η q
  let xNext : DvrSignFsHist n m Ψ t → EuclideanSpace ℝ (Fin d) :=
    fun hist ↦ x t hist - η • signVec (z t hist)
  have hx := memLp_dvrSignFsX (ν := ν) P hQ hQ_meas x₁ η q t
  have hz := memLp_dvrSignFsZ (ν := ν) P hQ hQ_meas x₁ η q t
  have hxNext : MemLp xNext 2 μt := hx.sub ((memLp_signVec_comp hz).const_smul η)
  have hint_ft := integrable_of_hasLipschitzGrad hsmooth hx
  have hint_fnext := integrable_of_hasLipschitzGrad hsmooth hxNext
  have hint_l1 := integrable_l1Norm_of_memLp (memLp_grad_of_hasLipschitzGrad hsmooth hx)
  have hint_err : Integrable (fun hist ↦ ‖dvrSignFsErr P Q x₁ η q t hist‖) μt :=
    ((memLp_dvrSignFsErr (ν := ν) P hQ hQ_meas x₁ η q t).integrable one_le_two).norm
  have hpt : ∀ hist : DvrSignFsHist n m Ψ t,
      η * Convex.lpNorm 1 (fsGlobalGrad P.gradComp (x t hist)) ≤
        fsGlobalObj P.fComp (x t hist) - fsGlobalObj P.fComp (xNext hist) +
          2 * η * Real.sqrt (d : ℝ) * ‖dvrSignFsErr P Q x₁ η q t hist‖ +
          P.L * η ^ 2 * (d : ℝ) / 2 := fun hist ↦ by
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (x t hist) (xNext hist)
    have hdiff : xNext hist - x t hist = -(η • signVec (z t hist)) := by
      dsimp only [xNext]; rw [sub_sub_cancel_left]
    have hnsq : ‖xNext hist - x t hist‖ ^ 2 = η ^ 2 * (d : ℝ) := by
      rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_signVec_sq]
    rw [show ⟪fsGlobalGrad P.gradComp (x t hist), xNext hist - x t hist⟫ =
          -η * ⟪fsGlobalGrad P.gradComp (x t hist), signVec (z t hist)⟫ by
        rw [hdiff, inner_neg_right, real_inner_smul_right]; ring, hnsq] at hdesc
    have halign := neg_inner_signVec_le_sqrt_norm (fsGlobalGrad P.gradComp (x t hist)) (z t hist)
    rw [dvrSignFsErr_apply]; linarith [mul_le_mul_of_nonneg_left halign hη]
  have hf_next_eq :
      ∫ hist, fsGlobalObj P.fComp (x (t + 1) hist) ∂(dvrSignFsMeasure n m ν (t + 1)) =
        ∫ hist, fsGlobalObj P.fComp (xNext hist) ∂μt := by
    have hmp : MeasurePreserving
        (Prod.fst : DvrSignFsHist n m Ψ t × FsStepSample n m Ψ → DvrSignFsHist n m Ψ t)
        (dvrSignFsMeasure n m ν (t + 1)) μt := by
      rw [dvrSignFsMeasure_succ]; exact MeasureTheory.measurePreserving_fst
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hint_fnext.aestronglyMeasurable)]; rfl
  have hsub : Integrable
      (fun hist ↦ fsGlobalObj P.fComp (x t hist) - fsGlobalObj P.fComp (xNext hist)) μt :=
    hint_ft.sub hint_fnext
  have herr_s := hint_err.const_mul (2 * η * Real.sqrt (d : ℝ))
  have hmid :
      Integrable (fun hist ↦ fsGlobalObj P.fComp (x t hist) - fsGlobalObj P.fComp (xNext hist) +
        2 * η * Real.sqrt (d : ℝ) * ‖dvrSignFsErr P Q x₁ η q t hist‖) μt := hsub.add herr_s
  have hrhs :
      Integrable (fun hist ↦ fsGlobalObj P.fComp (x t hist) - fsGlobalObj P.fComp (xNext hist) +
        2 * η * Real.sqrt (d : ℝ) * ‖dvrSignFsErr P Q x₁ η q t hist‖ +
        P.L * η ^ 2 * (d : ℝ) / 2) μt := hmid.add (integrable_const _)
  have hle := integral_mono (hint_l1.const_mul η) hrhs hpt
  rw [integral_const_mul, integral_add hmid (integrable_const _), integral_add hsub herr_s,
    integral_sub hint_ft hint_fnext, integral_const_mul, integral_const, probReal_univ,
    one_smul] at hle
  linarith [hf_next_eq]

/-- Theorem 6 for DVR-Sign-FS: under Assumptions 2 and 3 with
$a = 1 + \omega$ and $J_1$ given by Eq. (33), every iteration
satisfies Eq. (34) and the independent uniform output iterate satisfies
Eq. (35). -/
theorem thm_fs_master (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) {η Δ₀ : ℝ} (hη : 0 < η)
    (q K : ℕ) [NeZero q] [NeZero K] (hΔ₀ : P.initGap x₁ ≤ Δ₀) :
    (∀ t : ℕ, ∫ hist, ‖dvrSignFsErr P Q x₁ η q t hist‖ ^ 2 ∂(dvrSignFsMeasure n m ν t) ≤
        (1 + ω) * P.L ^ 2 * η ^ 2 * (d : ℝ) * ((q : ℝ) - 1) / (n : ℝ)) ∧
      uniformOutputExpectation K (dvrSignFsMeasure n m ν K)
        (fun t hist ↦ Convex.lpNorm 1
          (fsGlobalGrad P.gradComp (dvrSignFsXAt P Q x₁ η q K t hist))) ≤
        Δ₀ / (η * (K : ℝ)) + P.L * η * dvrSignFsJ1 d n q (1 + ω) := by
  refine ⟨fun t ↦ thm_fs_error P hQ hQ_meas x₁ η q t, ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  have hηK_pos : 0 < η * (K : ℝ) := mul_pos hη hK_pos
  have hsmooth := P.hasLipschitzGrad_global
  let F : ℕ → ℝ := fun t ↦
    ∫ hist, fsGlobalObj P.fComp (dvrSignFsX P Q x₁ η q t hist) ∂(dvrSignFsMeasure n m ν t)
  let G : ℕ → ℝ := fun t ↦ ∫ hist, Convex.lpNorm 1
    (fsGlobalGrad P.gradComp (dvrSignFsX P Q x₁ η q t hist)) ∂(dvrSignFsMeasure n m ν t)
  have herr_norm : ∀ t : ℕ,
      ∫ hist, ‖dvrSignFsErr P Q x₁ η q t hist‖ ∂(dvrSignFsMeasure n m ν t) ≤
        P.L * η * Real.sqrt (d : ℝ) * Real.sqrt ((1 + ω) * ((q : ℝ) - 1) / (n : ℝ)) := fun t ↦ by
    have hcs := integral_norm_le_sqrt_integral_norm_sq
      (memLp_dvrSignFsErr (ν := ν) P hQ hQ_meas x₁ η q t)
    have hsqrt_eq : Real.sqrt ((1 + ω) * P.L ^ 2 * η ^ 2 * (d : ℝ) * ((q : ℝ) - 1) / (n : ℝ)) =
        P.L * η * Real.sqrt (d : ℝ) * Real.sqrt ((1 + ω) * ((q : ℝ) - 1) / (n : ℝ)) := by
      rw [show (1 + ω) * P.L ^ 2 * η ^ 2 * (d : ℝ) * ((q : ℝ) - 1) / (n : ℝ) =
            (P.L * η) ^ 2 * (d : ℝ) * ((1 + ω) * ((q : ℝ) - 1) / (n : ℝ)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg P.L_nonneg hη.le)]
    exact hcs.trans ((Real.sqrt_le_sqrt (thm_fs_error P hQ hQ_meas x₁ η q t)).trans_eq hsqrt_eq)
  have hstep : ∀ t : ℕ,
      η * G t ≤ (F t - F (t + 1)) + P.L * η ^ 2 * dvrSignFsJ1 d n q (1 + ω) := fun t ↦ by
    have h1 := dvrSignFs_step_l1_descent_le P hQ hQ_meas x₁ hη.le q t
    have hmul := mul_le_mul_of_nonneg_left (herr_norm t)
      (by positivity : 0 ≤ 2 * η * Real.sqrt (d : ℝ))
    have hJ : 2 * η * Real.sqrt (d : ℝ) *
          (P.L * η * Real.sqrt (d : ℝ) * Real.sqrt ((1 + ω) * ((q : ℝ) - 1) / (n : ℝ))) +
        P.L * η ^ 2 * (d : ℝ) / 2 = P.L * η ^ 2 * dvrSignFsJ1 d n q (1 + ω) := by
      rw [dvrSignFsJ1_def]
      linear_combination 2 * P.L * η ^ 2 * Real.sqrt ((1 + ω) * ((q : ℝ) - 1) / (n : ℝ)) *
        Real.mul_self_sqrt (Nat.cast_nonneg d)
    dsimp only [F, G]; linarith
  have hsum : η * (∑ t ∈ Finset.range K, G t) ≤
      (F 0 - F K) + (K : ℝ) * (P.L * η ^ 2 * dvrSignFsJ1 d n q (1 + ω)) := by
    rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun t _ ↦ hstep t).trans_eq ?_
    rw [Finset.sum_add_distrib, show ∑ t ∈ Finset.range K, (F t - F (t + 1)) = F 0 - F K by
      linarith [Finset.sum_range_sub' F K]]; simp
  have hF0 : F 0 = fsGlobalObj P.fComp x₁ := by
    dsimp only [F]; rw [dvrSignFsMeasure_zero, integral_dirac]; rfl
  have hFK : P.fStar ≤ F K := by
    dsimp only [F]
    rw [show P.fStar = ∫ _hist : DvrSignFsHist n m Ψ K, P.fStar ∂(dvrSignFsMeasure n m ν K) by
      rw [integral_const, probReal_univ, one_smul]]
    exact integral_mono (integrable_const _) (integrable_of_hasLipschitzGrad hsmooth
      (memLp_dvrSignFsX P hQ hQ_meas x₁ η q K)) fun _ ↦ P.lower_bound _
  have hgap : F 0 - F K ≤ Δ₀ :=
    (by rw [hF0, P.initGap_def]; linarith : F 0 - F K ≤ P.initGap x₁).trans hΔ₀
  have hout : uniformOutputExpectation K (dvrSignFsMeasure n m ν K) (fun t hist ↦
      Convex.lpNorm 1 (fsGlobalGrad P.gradComp (dvrSignFsXAt P Q x₁ η q K t hist))) =
        (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, G t := by
    have hint_t : ∀ t : Fin K, Integrable (fun hist ↦ Convex.lpNorm 1
        (fsGlobalGrad P.gradComp (dvrSignFsX P Q x₁ η q t.1 hist)))
        (dvrSignFsMeasure n m ν t.1) := fun t ↦ integrable_l1Norm_of_memLp
      (memLp_grad_of_hasLipschitzGrad hsmooth (memLp_dvrSignFsX P hQ hQ_meas x₁ η q t.1))
    have hint_at : ∀ t : Fin K, Integrable (fun hist ↦ Convex.lpNorm 1
        (fsGlobalGrad P.gradComp (dvrSignFsXAt P Q x₁ η q K t hist)))
        (dvrSignFsMeasure n m ν K) := fun t ↦ memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr (hint_t t)).comp_measurePreserving
        (measurePreserving_dvrSignFsProj ν (Nat.le_of_lt t.2)))
    rw [uniformOutputExpectation_eq_avg hint_at, ← Fin.sum_univ_eq_sum_range G]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hmp := measurePreserving_dvrSignFsProj (n := n) (m := m) (Ψ := Ψ) ν (Nat.le_of_lt t.2)
    have heq := integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact (hint_t t).aestronglyMeasurable)
    rw [hmp.map_eq] at heq; exact heq.symm
  have hsum' : (η * (K : ℝ)) * ((K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, G t) ≤
      Δ₀ + (η * (K : ℝ)) * (P.L * η * dvrSignFsJ1 d n q (1 + ω)) := by
    rw [show (η * (K : ℝ)) * ((K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, G t) =
        η * ∑ t ∈ Finset.range K, G t by field_simp [hK_pos.ne']]; linarith
  rw [hout, ← le_div_iff₀' hηK_pos] at *
  linarith [show (Δ₀ + (η * (K : ℝ)) * (P.L * η * dvrSignFsJ1 d n q (1 + ω))) / (η * (K : ℝ)) =
    Δ₀ / (η * (K : ℝ)) + P.L * η * dvrSignFsJ1 d n q (1 + ω) by
      rw [add_div, mul_div_cancel_left₀ _ hηK_pos.ne']]
end MasterTheorem

/-! ### Target-Accuracy and Oracle-Complexity Corollary -/
/-- Target-accuracy stepsize $\eta = \frac{\epsilon}{2 L J_1}$ for DVR-Sign-FS
(Corollary 7, Eq. (36)). -/
def dvrSignFsEta (L : ℝ) (d n m : ℕ) (a ε : ℝ) : ℝ := ε / (2 * L * dvrSignFsJ1 d n m a)
/-- Defining formula for `dvrSignFsEta`. -/
theorem dvrSignFsEta_def (L : ℝ) (d n m : ℕ) (a ε : ℝ) :
    dvrSignFsEta L d n m a ε = ε / (2 * L * dvrSignFsJ1 d n m a) := by rfl
/-- Strict positivity of `dvrSignFsEta` for $0 < L$, $1 \le d$, and $0 < \epsilon$. -/
theorem dvrSignFsEta_pos {L : ℝ} (hL : 0 < L) {d : ℕ} (hd : 1 ≤ d) (n m : ℕ) (a : ℝ)
    {ε : ℝ} (hε : 0 < ε) : 0 < dvrSignFsEta L d n m a ε := by
  rw [dvrSignFsEta_def]; have hJ := dvrSignFsJ1_pos hd n m a; positivity
/-- Target-accuracy horizon $K = \max\{1, \lceil 4 L \Delta_0 J_1 / \epsilon^2 \rceil\}$
for DVR-Sign-FS with $q = m$ (Corollary 7, Eq. (36)). -/
def dvrSignFsHorizon (L Δ₀ : ℝ) (d n m : ℕ) (a ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (4 * L * Δ₀ * dvrSignFsJ1 d n m a / ε ^ 2))
/-- Defining formula for `dvrSignFsHorizon`. -/
theorem dvrSignFsHorizon_def (L Δ₀ : ℝ) (d n m : ℕ) (a ε : ℝ) : dvrSignFsHorizon L Δ₀ d n m a ε =
    max 1 (Nat.ceil (4 * L * Δ₀ * dvrSignFsJ1 d n m a / ε ^ 2)) := by rfl
/-- The target-accuracy horizon `dvrSignFsHorizon` is always at least `1`. -/
theorem dvrSignFsHorizon_ge_one (L Δ₀ : ℝ) (d n m : ℕ) (a ε : ℝ) :
    1 ≤ dvrSignFsHorizon L Δ₀ d n m a ε := le_max_left 1 _
/-- `dvrSignFsHorizon` is nonzero. -/
instance instNeZeroDvrSignFsHorizon (L Δ₀ : ℝ) (d n m : ℕ) (a ε : ℝ) :
    NeZero (dvrSignFsHorizon L Δ₀ d n m a ε) :=
  ⟨Nat.ne_of_gt (dvrSignFsHorizon_ge_one L Δ₀ d n m a ε)⟩

/-- Target-accuracy guarantee for DVR-Sign-FS (Corollary 7,
Eq. (36)) at any horizon $K \ge \mathrm{dvrSignFsHorizon}(P.L, \Delta_0, d, n, m, 1 + \omega,
\epsilon)$:
with $q = m$ and $\eta = \epsilon / (2 L J_1)$, $\mathbb{E}\|\nabla f(x_\tau)\|_1 \le \epsilon$. -/
theorem cor_fs_complexity_l1_accuracy_of_ge {n m d K : ℕ} [NeZero n] [NeZero m] [NeZero d]
    {Ψ : Type*} [MeasurableSpace Ψ] {ν : Measure Ψ} [IsProbabilityMeasure ν]
    {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω : ℝ}
    (P : FiniteSumProblem n m d) (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (x₁ : EuclideanSpace ℝ (Fin d))
    {Δ₀ ε : ℝ} (hL : 0 < P.L) (hε : 0 < ε) (hΔ₀ : P.initGap x₁ ≤ Δ₀)
    (hK : dvrSignFsHorizon P.L Δ₀ d n m (1 + ω) ε ≤ K) :
    uniformOutputExpectation K (dvrSignFsMeasure n m ν K)
      (fun t hist ↦ Convex.lpNorm 1 (fsGlobalGrad P.gradComp
        (dvrSignFsXAt P Q x₁ (dvrSignFsEta P.L d n m (1 + ω) ε) m K t hist))) ≤ ε := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hK_one : 1 ≤ K := (dvrSignFsHorizon_ge_one P.L Δ₀ d n m (1 + ω) ε).trans hK
  have : NeZero K := ⟨Nat.ne_of_gt hK_one⟩
  set J1 : ℝ := dvrSignFsJ1 d n m (1 + ω)
  set η : ℝ := dvrSignFsEta P.L d n m (1 + ω) ε
  have hJ1 : 0 < J1 := dvrSignFsJ1_pos hd n m (1 + ω)
  have hη : 0 < η := dvrSignFsEta_pos hL hd n m (1 + ω) hε
  have hmaster := (thm_fs_master P hQ hQ_meas x₁ hη m K hΔ₀).2
  have hterm2 : P.L * η * J1 = ε / 2 := by
    have hη_eq : η = ε / (2 * P.L * J1) := dvrSignFsEta_def P.L d n m (1 + ω) ε
    rw [hη_eq]; field_simp [hL.ne', hJ1.ne']
  have hK_ge : 4 * P.L * Δ₀ * J1 / ε ^ 2 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right 1 _).trans hK))
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK_one
  have hterm1 : Δ₀ / (η * (K : ℝ)) ≤ ε / 2 := by
    rw [div_le_iff₀ (mul_pos hη hK_pos)]
    have hmul := mul_le_mul_of_nonneg_left hK_ge (by positivity : 0 ≤ ε ^ 2 / (4 * P.L * J1))
    have hlhs : ε ^ 2 / (4 * P.L * J1) * (4 * P.L * Δ₀ * J1 / ε ^ 2) = Δ₀ := by
      field_simp [hL.ne', hJ1.ne', hε.ne']
    have hrhs : ε ^ 2 / (4 * P.L * J1) * (K : ℝ) = ε / 2 * (η * (K : ℝ)) := by
      have hη_eq : η = ε / (2 * P.L * J1) := dvrSignFsEta_def P.L d n m (1 + ω) ε
      rw [hη_eq]; field_simp [hL.ne', hJ1.ne']; ring
    linarith
  linarith

/-- Corollary 7 (`\label{cor:fs-complexity-l1}`, Eq. (36)) accuracy guarantee for DVR-Sign-FS at
$q = m$, $\eta = \epsilon / (2 L J_1)$, and horizon
$K = \max\{1, \lceil 4 L \Delta_0 J_1 / \epsilon^2 \rceil\}$:
$\mathbb{E}\|\nabla f(x_\tau)\|_1 \le \epsilon$. -/
theorem cor_fs_complexity_l1_accuracy {n m d : ℕ} [NeZero n] [NeZero m] [NeZero d]
    {Ψ : Type*} [MeasurableSpace Ψ] {ν : Measure Ψ} [IsProbabilityMeasure ν]
    {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω : ℝ}
    (P : FiniteSumProblem n m d) (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (x₁ : EuclideanSpace ℝ (Fin d))
    {Δ₀ ε : ℝ} (hL : 0 < P.L) (hε : 0 < ε) (hΔ₀ : P.initGap x₁ ≤ Δ₀) :
    uniformOutputExpectation (dvrSignFsHorizon P.L Δ₀ d n m (1 + ω) ε)
      (dvrSignFsMeasure n m ν (dvrSignFsHorizon P.L Δ₀ d n m (1 + ω) ε))
      (fun t hist ↦ Convex.lpNorm 1 (fsGlobalGrad P.gradComp
        (dvrSignFsXAt P Q x₁ (dvrSignFsEta P.L d n m (1 + ω) ε) m
          (dvrSignFsHorizon P.L Δ₀ d n m (1 + ω) ε) t hist))) ≤ ε :=
  cor_fs_complexity_l1_accuracy_of_ge P hQ hQ_meas x₁ hL hε hΔ₀ le_rfl

/-- Explicit upper bound on the target-accuracy iteration horizon `dvrSignFsHorizon`
(Corollary 7, Eq. (36), Appendix C.3). -/
theorem dvrSignFsHorizon_le {L Δ₀ a ε : ℝ} {d n m : ℕ} (hL : 0 ≤ L) (hΔ₀ : 0 ≤ Δ₀) (hε : 0 < ε) :
    (dvrSignFsHorizon L Δ₀ d n m a ε : ℝ) ≤ 1 + (4 * L * Δ₀ * (d : ℝ) / ε ^ 2) *
      (1 / 2 + 2 * Real.sqrt (a * ((m : ℝ) - 1) / (n : ℝ))) := by
  set x : ℝ := 4 * L * Δ₀ * dvrSignFsJ1 d n m a / ε ^ 2
  have hx : 0 ≤ x := by have hJ := dvrSignFsJ1_nonneg d n m a; positivity
  have hK : (dvrSignFsHorizon L Δ₀ d n m a ε : ℝ) ≤ 1 + x := by
    rw [dvrSignFsHorizon_def, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) ((Nat.ceil_lt_add_one hx).le.trans_eq (add_comm x 1))
  have hx_eq : x = (4 * L * Δ₀ * (d : ℝ) / ε ^ 2) *
      (1 / 2 + 2 * Real.sqrt (a * ((m : ℝ) - 1) / (n : ℝ))) := by
    dsimp only [x]; rw [dvrSignFsJ1_def]; ring
  linarith

/-- Total component-gradient complexity bound for DVR-Sign-FS (Corollary 7, Eq. (37), via Eq.
(C.5)). -/
theorem dvrSignFs_gradCount_le {L Δ₀ a ε : ℝ} {d n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hL : 0 ≤ L) (hΔ₀ : 0 ≤ Δ₀) (ha : 0 ≤ a) (hε : 0 < ε) :
    (dvrFsGradCount n m (dvrSignFsHorizon L Δ₀ d n m a ε) m : ℝ) ≤
      4 * (n * m : ℝ) + (12 * L * Δ₀ * (d : ℝ) / ε ^ 2) *
        ((n : ℝ) / 2 + 2 * Real.sqrt (a * (n * m : ℝ))) := by
  have hcost := dvrFsGradCount_le (n := n) (dvrSignFsHorizon_ge_one L Δ₀ d n m a ε) hm
  have hK_le := dvrSignFsHorizon_le (L := L) (Δ₀ := Δ₀) (a := a) (d := d) (n := n) (m := m)
    hL hΔ₀ hε
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn_le_M : (n : ℝ) ≤ (n * m : ℝ) := by nlinarith
  have hsqrt_le : (n : ℝ) * Real.sqrt (a * ((m : ℝ) - 1) / (n : ℝ)) ≤
      Real.sqrt (a * (n * m : ℝ)) := by
    rw [show (n : ℝ) * Real.sqrt (a * ((m : ℝ) - 1) / (n : ℝ)) =
          Real.sqrt ((n : ℝ) ^ 2 * (a * ((m : ℝ) - 1) / (n : ℝ))) by
        rw [Real.sqrt_mul (sq_nonneg (n : ℝ)), Real.sqrt_sq hn_pos.le],
      show (n : ℝ) ^ 2 * (a * ((m : ℝ) - 1) / (n : ℝ)) = a * (n : ℝ) * ((m : ℝ) - 1) by
        field_simp [hn_pos.ne']]
    exact Real.sqrt_le_sqrt (by have := mul_nonneg ha hn_pos.le; nlinarith)
  have hmul_K := mul_le_mul_of_nonneg_left hK_le (by positivity : 0 ≤ 3 * (n : ℝ))
  have hprod_scaled := mul_le_mul_of_nonneg_left
    (by linarith : (n : ℝ) * (1 / 2 + 2 * Real.sqrt (a * ((m : ℝ) - 1) / (n : ℝ))) ≤
      (n : ℝ) / 2 + 2 * Real.sqrt (a * (n * m : ℝ)))
    (by positivity : 0 ≤ 12 * L * Δ₀ * (d : ℝ) / ε ^ 2)
  have halg : 3 * (n : ℝ) * (1 + (4 * L * Δ₀ * (d : ℝ) / ε ^ 2) *
      (1 / 2 + 2 * Real.sqrt (a * ((m : ℝ) - 1) / (n : ℝ)))) =
      3 * (n : ℝ) + (12 * L * Δ₀ * (d : ℝ) / ε ^ 2) *
        ((n : ℝ) * (1 / 2 + 2 * Real.sqrt (a * ((m : ℝ) - 1) / (n : ℝ)))) := by ring
  linarith

/-- Post-corollary worker-scaling specialization of `dvrSignFs_gradCount_le` for $n \le C a m$,
yielding the centralized order $O(M + d \sqrt{a M} / \epsilon^2)$. -/
theorem dvrSignFs_gradCount_le_of_workers_le {L Δ₀ a ε : ℝ} (C : ℝ) {d n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hL : 0 ≤ L) (hΔ₀ : 0 ≤ Δ₀) (ha : 0 ≤ a) (hε : 0 < ε)
    (hC : 0 ≤ C) (hworkers : (n : ℝ) ≤ C * a * (m : ℝ)) :
    (dvrFsGradCount n m (dvrSignFsHorizon L Δ₀ d n m a ε) m : ℝ) ≤ 4 * (n * m : ℝ) +
      (12 * (Real.sqrt C / 2 + 2) * L * Δ₀ * (d : ℝ) * Real.sqrt (a * (n * m : ℝ))) / ε ^ 2 := by
  have hbase := dvrSignFs_gradCount_le (L := L) (Δ₀ := Δ₀) (a := a) (d := d) hn hm hL hΔ₀ ha hε
  have hn_sq : (n : ℝ) ^ 2 ≤ C * (a * (n * m : ℝ)) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
  have hn_le : (n : ℝ) ≤ Real.sqrt C * Real.sqrt (a * (n * m : ℝ)) :=
    calc (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg n)).symm
      _ ≤ Real.sqrt (C * (a * (n * m : ℝ))) := Real.sqrt_le_sqrt hn_sq
      _ = Real.sqrt C * Real.sqrt (a * (n * m : ℝ)) := Real.sqrt_mul hC _
  have hscaled := mul_le_mul_of_nonneg_left
    (by linarith : (n : ℝ) / 2 + 2 * Real.sqrt (a * (n * m : ℝ)) ≤
      (Real.sqrt C / 2 + 2) * Real.sqrt (a * (n * m : ℝ)))
    (by positivity : 0 ≤ 12 * L * Δ₀ * (d : ℝ) / ε ^ 2)
  have halg : (12 * L * Δ₀ * (d : ℝ) / ε ^ 2) *
      ((Real.sqrt C / 2 + 2) * Real.sqrt (a * (n * m : ℝ))) =
      (12 * (Real.sqrt C / 2 + 2) * L * Δ₀ * (d : ℝ) * Real.sqrt (a * (n * m : ℝ))) / ε ^ 2 := by
    ring
  linarith

/-- Unit-constant specialization ($C = 1$) of `dvrSignFs_gradCount_le_of_workers_le` for
$n \le a m$. -/
theorem dvrSignFs_gradCount_le_of_workers_le_one {L Δ₀ a ε : ℝ} {d n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hL : 0 ≤ L) (hΔ₀ : 0 ≤ Δ₀) (ha : 0 ≤ a) (hε : 0 < ε)
    (hworkers : (n : ℝ) ≤ a * (m : ℝ)) :
    (dvrFsGradCount n m (dvrSignFsHorizon L Δ₀ d n m a ε) m : ℝ) ≤ 4 * (n * m : ℝ) +
      (30 * L * Δ₀ * (d : ℝ) * Real.sqrt (a * (n * m : ℝ))) / ε ^ 2 := by
  have h := dvrSignFs_gradCount_le_of_workers_le 1 (d := d) hn hm hL hΔ₀ ha hε zero_le_one
    (by simpa [one_mul] using hworkers)
  norm_num at h; exact h

/-! ### Genuine Non-Degenerate Intended-Domain Witnesses -/
/-- Intended-domain instantiation of `thm_fs_master` on `heterogeneousFiniteSumProblem` paired
with `Optimization.rademacherCompressor` ($\omega = 1$, $a = 2$). -/
theorem dvrSignFs_witness_heterogeneous_thm_fs_master {η : ℝ} (hη : 0 < η)
    (q K : ℕ) [NeZero q] [NeZero K] :
    0 < heterogeneousFiniteSumProblem.initGap basis0 ∧
      (∀ t : ℕ, ∫ hist, ‖dvrSignFsErr heterogeneousFiniteSumProblem
          Optimization.rademacherCompressor basis0 η q t hist‖ ^ 2
          ∂(dvrSignFsMeasure 2 2 Optimization.fairCoinMeasure t) ≤
        2 * heterogeneousFiniteSumProblem.L ^ 2 * η ^ 2 * (2 : ℝ) * ((q : ℝ) - 1) / (2 : ℝ)) ∧
      uniformOutputExpectation K (dvrSignFsMeasure 2 2 Optimization.fairCoinMeasure K)
        (fun t hist ↦ Convex.lpNorm 1 (fsGlobalGrad heterogeneousFiniteSumProblem.gradComp
          (dvrSignFsXAt heterogeneousFiniteSumProblem Optimization.rademacherCompressor basis0
            η q K t hist))) ≤
        (1 / 2) / (η * (K : ℝ)) + heterogeneousFiniteSumProblem.L * η * dvrSignFsJ1 2 2 q 2 := by
  have hm := thm_fs_master heterogeneousFiniteSumProblem
    (Optimization.isUnbiasedCompressor_rademacherCompressor (H := EuclideanSpace ℝ (Fin 2)))
    (Optimization.stronglyMeasurable_uncurry_rademacherCompressor (H := EuclideanSpace ℝ (Fin 2)))
    basis0 hη q K (le_of_eq heterogeneousFiniteSumProblem_initGap)
  have ha : (1 : ℝ) + 1 = 2 := by norm_num
  exact ⟨by rw [heterogeneousFiniteSumProblem_initGap]; norm_num,
    fun t ↦ by simpa [ha] using hm.1 t, by simpa [ha] using hm.2⟩

/-- Intended-domain witness instantiating both `thm_fs_master` and `cor_fs_complexity_l1_accuracy`
directly on `heterogeneousFiniteSumProblem` paired with `Optimization.rademacherCompressor`
($\omega = 1$, $a = 2$). -/
theorem dvrSignFs_witness_concrete_rademacher {ε : ℝ} (hε : 0 < ε) :
    heterogeneousFiniteSumProblem.gradComp 0 0 basis0 ≠
        heterogeneousFiniteSumProblem.gradComp 0 1 basis0 ∧
      0 < heterogeneousFiniteSumProblem.initGap basis0 ∧
      (∀ t : ℕ, ∫ hist, ‖dvrSignFsErr heterogeneousFiniteSumProblem
          Optimization.rademacherCompressor basis0
          (dvrSignFsEta heterogeneousFiniteSumProblem.L 2 2 2 2 ε) 2 t hist‖ ^ 2
          ∂(dvrSignFsMeasure 2 2 Optimization.fairCoinMeasure t) ≤
        2 * heterogeneousFiniteSumProblem.L ^ 2 *
          (dvrSignFsEta heterogeneousFiniteSumProblem.L 2 2 2 2 ε) ^ 2) ∧
      uniformOutputExpectation (dvrSignFsHorizon heterogeneousFiniteSumProblem.L (1 / 2) 2 2 2 2 ε)
        (dvrSignFsMeasure 2 2 Optimization.fairCoinMeasure
          (dvrSignFsHorizon heterogeneousFiniteSumProblem.L (1 / 2) 2 2 2 2 ε))
        (fun t hist ↦ Convex.lpNorm 1 (fsGlobalGrad heterogeneousFiniteSumProblem.gradComp
          (dvrSignFsXAt heterogeneousFiniteSumProblem Optimization.rademacherCompressor basis0
            (dvrSignFsEta heterogeneousFiniteSumProblem.L 2 2 2 2 ε) 2
            (dvrSignFsHorizon heterogeneousFiniteSumProblem.L (1 / 2) 2 2 2 2 ε) t hist))) ≤ ε := by
  have hQ := Optimization.isUnbiasedCompressor_rademacherCompressor (H := EuclideanSpace ℝ (Fin 2))
  have hQ_meas :=
    Optimization.stronglyMeasurable_uncurry_rademacherCompressor (H := EuclideanSpace ℝ (Fin 2))
  have hη : 0 < dvrSignFsEta heterogeneousFiniteSumProblem.L 2 2 2 2 ε :=
    dvrSignFsEta_pos heterogeneousFiniteSumProblem_L_pos (by decide) 2 2 2 hε
  have ha : (1 : ℝ) + 1 = 2 := by norm_num
  have hmaster := thm_fs_master heterogeneousFiniteSumProblem hQ hQ_meas basis0 hη 2
    (dvrSignFsHorizon heterogeneousFiniteSumProblem.L (1 / 2) 2 2 2 2 ε)
    (le_of_eq heterogeneousFiniteSumProblem_initGap)
  have hcor := cor_fs_complexity_l1_accuracy heterogeneousFiniteSumProblem hQ hQ_meas basis0
    heterogeneousFiniteSumProblem_L_pos hε (le_of_eq heterogeneousFiniteSumProblem_initGap)
  refine ⟨heterogeneousFiniteSumProblem_heterogeneous,
    by rw [heterogeneousFiniteSumProblem_initGap]; norm_num, fun t ↦ ?_, ?_⟩
  · have ht := hmaster.1 t
    simpa [ha] using ht.trans_eq (by ring)
  · rw [ha] at hcor; exact hcor

end Papers.arxiv_2609_18656

end
