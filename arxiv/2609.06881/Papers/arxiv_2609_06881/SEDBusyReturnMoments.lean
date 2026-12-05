module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanne van Kempen, Jaron Sanders, Fiona
   Sloothaak, Maarten G. Wolf, "Learning Adaptive SED for heterogeneous load balancing",
   arXiv:2609.06881 (v1), https://arxiv.org/abs/2609.06881v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06881.LASEDFiltration
public import Papers.arxiv_2609_06881.SEDBusyOverflow
public import Papers.arxiv_2609_06881.SEDMoments

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moments of the Return Time to $(0, 0)$ and Busy-Cycle Integrability for $\mathrm{SED}(r)$

Proves almost-sure finiteness of the origin entrance time $T_{\mathbf{0}}$, the $\mathrm{LASED}$
episode start epochs $H_k^{\mathrm{ep}}$, and the busy-cycle return epoch `sedBusyEpochReturn`
under subcritical load $\lambda < \mu_1 + \mu_2$ and $r > 0$. Establishes explicit first- and
second-moment bounds `betaBound` and `gammaBound` for $T_{\mathbf{0}}$ from arbitrary initial
states $q \in \mathbb{N}^2$ via finite-attempt excursion partial sums,
Cauchy--Schwarz / $L^2$ Minkowski triangle inequality, and monotone convergence, together with
square-integrability of the busy-cycle duration, verified under standard Lean axioms.

## Main declarations

`sedAttempts`, `ae_sedEpochEntrance_zero_ne_top`, `ae_sedEntranceTime_zero_ne_top`,
`ae_episodeStartEpoch_ne_top`, `lem_E_B_bnd`, `ae_sedBusyEpochReturn_ne_top`,
`integrable_sedBusyEpochTime_and_sq`.

## Source correspondence

* `\label{lem:E_B_bnd}`, `\label{eq:bnd_B_squared_final}`
  (`SEDPolicy.tex`, `Appendix.tex`): `sedAttempts`, `ae_sedEntranceTime_zero_ne_top`,
  `lem_E_B_bnd`.
* `\label{lem:bnd_arrivals_episode}` (`ProofOutline.tex`, `Appendix.tex`):
  `ae_episodeStartEpoch_ne_top`, `ae_sedBusyEpochReturn_ne_top`,
  `integrable_sedBusyEpochTime_and_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06881

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Finite-attempt excursion partial sums and measurability -/

/-- Finite-attempt excursion accumulator up to $N$ cycles between
$\{(0, 0)\} \cup \mathcal{B}_r$ and $\mathcal{C}_r$, returning `(elapsedTime, reachedZero)`. -/
noncomputable def sedAttempts (lam μ₁ μ₂ r : ℝ) :
    ℕ → ℕ × ℕ → SystemSample → ℝ × Bool
  | 0, _, _ => (0, false)
  | N + 1, y, ω =>
    let A0 : Set (ℕ × ℕ) := {(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r
    let C : Set (ℕ × ℕ) := compactSetC lam μ₁ μ₂ r
    let τ1 := sedEpochEntrance r y A0 ω
    if τ1 = ⊤ then (0, false)
    else
      let n1 := τ1.untopD 0
      let t1 := (epochTime n1 ω : ℝ)
      let b := sedEpochChain r y n1 ω
      if b = (0, 0) then (t1, true)
      else
        let ω1 := shiftSample n1 ω
        let τ2 := sedEpochEntrance r b C ω1
        if τ2 = ⊤ then (t1, false)
        else
          let n2 := τ2.untopD 0
          let t2 := (epochTime n2 ω1 : ℝ)
          let y' := sedEpochChain r b n2 ω1
          let ω2 := shiftSample n2 ω1
          let res := sedAttempts lam μ₁ μ₂ r N y' ω2
          (t1 + t2 + res.1, res.2)

@[simp] lemma sedAttempts_zero (lam μ₁ μ₂ r : ℝ) (y : ℕ × ℕ) (ω : SystemSample) :
    sedAttempts lam μ₁ μ₂ r 0 y ω = (0, false) := by rfl

lemma sedAttempts_succ (lam μ₁ μ₂ r : ℝ) (N : ℕ) (y : ℕ × ℕ) (ω : SystemSample) :
    sedAttempts lam μ₁ μ₂ r (N + 1) y ω =
      let A0 : Set (ℕ × ℕ) := {(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r
      let C : Set (ℕ × ℕ) := compactSetC lam μ₁ μ₂ r
      let τ1 := sedEpochEntrance r y A0 ω
      if τ1 = ⊤ then (0, false)
      else
        let n1 := τ1.untopD 0
        let t1 := (epochTime n1 ω : ℝ)
        let b := sedEpochChain r y n1 ω
        if b = (0, 0) then (t1, true)
        else
          let ω1 := shiftSample n1 ω
          let τ2 := sedEpochEntrance r b C ω1
          if τ2 = ⊤ then (t1, false)
          else
            let n2 := τ2.untopD 0
            let t2 := (epochTime n2 ω1 : ℝ)
            let y' := sedEpochChain r b n2 ω1
            let ω2 := shiftSample n2 ω1
            let res := sedAttempts lam μ₁ μ₂ r N y' ω2
            (t1 + t2 + res.1, res.2) := by rfl

private lemma measurable_stoppingTime
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace SystemSample)}
    {τ : SystemSample → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) : Measurable τ := by
  intro S _
  rw [show τ ⁻¹' S = ⋃ e ∈ S, {ω | τ ω = e} by ext ω; simp]
  refine MeasurableSet.iUnion fun e ↦ MeasurableSet.iUnion fun _ ↦ ?_
  cases e with
  | top => exact hτ.measurableSet_eq_top
  | coe n => exact ℱ.le n _ (hτ.measurableSet_eq_of_countable n)

private lemma measurable_eval_countable {ι α : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace α] {F : ι → SystemSample → α}
    (hF : ∀ i, Measurable (F i)) {κ : SystemSample → ι} (hκ : Measurable κ) :
    Measurable (fun ω ↦ F (κ ω) ω) := by
  intro S hS
  rw [show (fun ω ↦ F (κ ω) ω) ⁻¹' S = ⋃ i : ι, {ω | κ ω = i} ∩ F i ⁻¹' S by ext ω; simp]
  exact MeasurableSet.iUnion fun i ↦ (hκ (measurableSet_singleton i)).inter (hF i hS)

private lemma measurable_sedAttempts (lam μ₁ μ₂ r : ℝ) (N : ℕ) :
    ∀ y : ℕ × ℕ, Measurable (sedAttempts lam μ₁ μ₂ r N y) := by
  induction N with
  | zero =>
    intro y
    rw [show sedAttempts lam μ₁ μ₂ r 0 y = fun _ ↦ (0, false) from
      funext (sedAttempts_zero lam μ₁ μ₂ r y)]
    exact measurable_const
  | succ N ih =>
    intro y
    let A0 : Set (ℕ × ℕ) := {(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r
    let C : Set (ℕ × ℕ) := compactSetC lam μ₁ μ₂ r
    let τ1 : SystemSample → WithTop ℕ := sedEpochEntrance r y A0
    have hτ1 := measurable_stoppingTime (isStoppingTime_sedEpochEntrance r y A0)
    have hn1 : Measurable (fun ω ↦ (τ1 ω).untopD 0) :=
      (measurable_of_countable (fun w : WithTop ℕ ↦ w.untopD 0)).comp hτ1
    have hb : Measurable (fun ω ↦ sedEpochChain r y ((τ1 ω).untopD 0) ω) :=
      measurable_eval_countable (fun n ↦ measurable_sedEpochChain r y n) hn1
    let stage2 : ℕ × (ℕ × ℕ) → SystemSample → ℝ × Bool := fun p ω ↦
      if p.2 = (0, 0) then ((epochTime p.1 ω : ℝ), true)
      else
        let ω1 := shiftSample p.1 ω
        let τ2 := sedEpochEntrance r p.2 C ω1
        if τ2 = ⊤ then ((epochTime p.1 ω : ℝ), false)
        else
          let n2 := τ2.untopD 0
          let res := sedAttempts lam μ₁ μ₂ r N (sedEpochChain r p.2 n2 ω1) (shiftSample n2 ω1)
          ((epochTime p.1 ω : ℝ) + (epochTime n2 ω1 : ℝ) + res.1, res.2)
    have hstage2 : ∀ p : ℕ × (ℕ × ℕ), Measurable (stage2 p) := fun ⟨n1, b⟩ ↦ by
      dsimp only [stage2]
      by_cases hb0 : b = (0, 0)
      · simp only [hb0, ↓reduceIte]
        exact (measurable_epochTime n1).coe_nnreal_real.prodMk measurable_const
      · simp only [hb0, ↓reduceIte]
        have hτ2 := (measurable_stoppingTime (isStoppingTime_sedEpochEntrance r b C)).comp
          (measurable_shiftSample n1)
        have hn2 : Measurable (fun ω ↦ (sedEpochEntrance r b C (shiftSample n1 ω)).untopD 0) :=
          (measurable_of_countable (fun w : WithTop ℕ ↦ w.untopD 0)).comp hτ2
        have hy' := measurable_eval_countable
          (fun n2 ↦ (measurable_sedEpochChain r b n2).comp (measurable_shiftSample n1)) hn2
        let G : ℕ × (ℕ × ℕ) → SystemSample → ℝ × Bool := fun q ω ↦
          let res := sedAttempts lam μ₁ μ₂ r N q.2 (shiftSample q.1 (shiftSample n1 ω))
          ((epochTime n1 ω : ℝ) + (epochTime q.1 (shiftSample n1 ω) : ℝ) + res.1, res.2)
        have hG : ∀ q : ℕ × (ℕ × ℕ), Measurable (G q) := fun q ↦ by
          have hres := (ih q.2).comp ((measurable_shiftSample q.1).comp (measurable_shiftSample n1))
          exact (((measurable_epochTime n1).coe_nnreal_real.add
            ((measurable_epochTime q.1).comp (measurable_shiftSample n1)).coe_nnreal_real).add
              (measurable_fst.comp hres)).prodMk (measurable_snd.comp hres)
        exact Measurable.ite (hτ2 (measurableSet_singleton ⊤))
          ((measurable_epochTime n1).coe_nnreal_real.prodMk measurable_const)
          (measurable_eval_countable hG (hn2.prodMk hy'))
    have hfull : sedAttempts lam μ₁ μ₂ r (N + 1) y = fun ω ↦
        if τ1 ω = ⊤ then (0, false) else stage2 ((τ1 ω).untopD 0, sedEpochChain r y
          ((τ1 ω).untopD 0) ω) ω := by ext ω : 1; simp only [sedAttempts_succ, stage2]; rfl
    rw [hfull]
    exact Measurable.ite (hτ1 (measurableSet_singleton ⊤)) measurable_const
      (measurable_eval_countable hstage2 (hn1.prodMk hb))

private lemma measurable_sedAttempts_fst (lam μ₁ μ₂ r : ℝ) (N : ℕ) (y : ℕ × ℕ) :
    Measurable (fun ω ↦ (sedAttempts lam μ₁ μ₂ r N y ω).1) :=
  measurable_fst.comp (measurable_sedAttempts lam μ₁ μ₂ r N y)

private lemma measurableSet_sedAttempts_snd_eq_false (lam μ₁ μ₂ r : ℝ) (N : ℕ) (y : ℕ × ℕ) :
    MeasurableSet {ω | (sedAttempts lam μ₁ μ₂ r N y ω).2 = false} :=
  (measurable_snd.comp (measurable_sedAttempts lam μ₁ μ₂ r N y)) (measurableSet_singleton false)

/-! ### 2. Pathwise monotonicity and comparison with $T_{(0, 0)}$ -/

private lemma sedAttempts_fst_nonneg (lam μ₁ μ₂ r : ℝ) (N : ℕ) :
    ∀ y ω, 0 ≤ (sedAttempts lam μ₁ μ₂ r N y ω).1 := by
  induction N with
  | zero => intro y ω; simp
  | succ N ih =>
    intro y ω; rw [sedAttempts_succ]; dsimp only; split_ifs
    · exact le_rfl
    · exact NNReal.coe_nonneg _
    · exact NNReal.coe_nonneg _
    · exact add_nonneg (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (ih _ _)

private lemma sedAttempts_fst_mono_step (lam μ₁ μ₂ r : ℝ) (N : ℕ) :
    ∀ y ω, (sedAttempts lam μ₁ μ₂ r N y ω).1 ≤ (sedAttempts lam μ₁ μ₂ r (N + 1) y ω).1 := by
  induction N with
  | zero =>
    intro y ω; simp only [sedAttempts_zero]; exact sedAttempts_fst_nonneg lam μ₁ μ₂ r 1 y ω
  | succ N ih =>
    intro y ω; rw [sedAttempts_succ, sedAttempts_succ]; dsimp only; split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact add_le_add le_rfl (ih _ _)

private lemma sedAttempts_fst_mono (lam μ₁ μ₂ r : ℝ) (y : ℕ × ℕ) (ω : SystemSample) :
    Monotone (fun N ↦ (sedAttempts lam μ₁ μ₂ r N y ω).1) :=
  monotone_nat_of_le_succ fun N ↦ sedAttempts_fst_mono_step lam μ₁ μ₂ r N y ω

private lemma sedEpochChain_mem_of_sedEpochEntrance_ne_top {r : ℝ} {q : ℕ × ℕ} {A : Set (ℕ × ℕ)}
    {ω : SystemSample} (hne : sedEpochEntrance r q A ω ≠ ⊤) :
    sedEpochChain r q ((sedEpochEntrance r q A ω).untopD 0) ω ∈ A := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
  have hm := hittingAfter_mem_set_of_ne_top
    (by rw [← sedEpochEntrance_apply]; exact hne : hittingAfter (sedEpochChain r q) A 0 ω ≠ ⊤)
  have hu : (hittingAfter (sedEpochChain r q) A 0 ω).untopA =
      (sedEpochEntrance r q A ω).untopD 0 := by rw [← sedEpochEntrance_apply, ← hk]; rfl
  rwa [hu] at hm

private lemma notMem_of_lt_sedEpochEntrance {r : ℝ} {q : ℕ × ℕ} {A : Set (ℕ × ℕ)}
    {ω : SystemSample} {i : ℕ} (hi : WithTop.some i < sedEpochEntrance r q A ω) :
    sedEpochChain r q i ω ∉ A := by
  rw [sedEpochEntrance_apply] at hi; exact notMem_of_lt_hittingAfter hi (Nat.zero_le i)

private lemma sedEpochEntrance_zero_eq_add {r : ℝ} {q : ℕ × ℕ} {ω : SystemSample} {n m : ℕ}
    (hno0 : ∀ i < n, sedEpochChain r q i ω ≠ (0, 0))
    (hm : sedEpochEntrance r (sedEpochChain r q n ω) {(0, 0)} (shiftSample n ω) =
      WithTop.some m) :
    sedEpochEntrance r q {(0, 0)} ω = WithTop.some (n + m) := by
  refine le_antisymm ?_ ?_
  · rw [sedEpochEntrance_apply]; refine hittingAfter_le_of_mem (Nat.zero_le _) ?_
    rw [sedEpochChain_shiftSample]
    have hmem := sedEpochChain_mem_of_sedEpochEntrance_ne_top (hm ▸ WithTop.coe_ne_top)
    rwa [hm, WithTop.untopD_coe] at hmem
  · by_contra hlt
    rw [not_le, sedEpochEntrance_apply, hittingAfter_lt_iff] at hlt
    obtain ⟨j, ⟨-, hj⟩, hj0⟩ := hlt
    by_cases hjn : j < n
    · exact hno0 j hjn hj0
    · have hj' : j = n + (j - n) := by omega
      have hmem : sedEpochChain r (sedEpochChain r q n ω) (j - n) (shiftSample n ω) = (0, 0) := by
        rw [← sedEpochChain_shiftSample, ← hj']; exact hj0
      exact notMem_of_lt_sedEpochEntrance
        (hm ▸ WithTop.coe_lt_coe.mpr (by omega : j - n < m)) hmem

private lemma sedEpochEntrance_zero_of_shift {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) {y : ℕ × ℕ} {ω : SystemSample} {n1 n2 : ℕ}
    (hn1 : sedEpochEntrance r y ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω = WithTop.some n1)
    (hb : sedEpochChain r y n1 ω ≠ (0, 0))
    (hn2 : sedEpochEntrance r (sedEpochChain r y n1 ω) (compactSetC lam μ₁ μ₂ r)
      (shiftSample n1 ω) = WithTop.some n2) :
    (∀ i < n1 + n2, sedEpochChain r y i ω ≠ (0, 0)) ∧
      ∀ K : ℕ, sedEpochEntrance r y {(0, 0)} ω = WithTop.some K →
        n1 + n2 ≤ K ∧
          sedEpochEntrance r (sedEpochChain r (sedEpochChain r y n1 ω) n2 (shiftSample n1 ω))
            {(0, 0)} (shiftSample n2 (shiftSample n1 ω)) = WithTop.some (K - (n1 + n2)) := by
  have h0C : (0, 0) ∈ compactSetC lam μ₁ μ₂ r := zero_mem_compactSetC hlam hμ₁ hμ₂ hstab
  have hno0 : ∀ i < n1 + n2, sedEpochChain r y i ω ≠ (0, 0) := fun i hi h0 ↦ by
    by_cases hin1 : i < n1
    · exact notMem_of_lt_sedEpochEntrance (hn1 ▸ WithTop.coe_lt_coe.mpr hin1) (h0 ▸ Or.inl rfl)
    · rcases eq_or_lt_of_le (not_lt.mp hin1) with rfl | hlt
      · exact hb h0
      · have hch : sedEpochChain r (sedEpochChain r y n1 ω) (i - n1)
            (shiftSample n1 ω) = (0, 0) := by
          rw [← sedEpochChain_shiftSample, Nat.add_sub_cancel' (not_lt.mp hin1)]; exact h0
        exact notMem_of_lt_sedEpochEntrance
          (hn2 ▸ WithTop.coe_lt_coe.mpr (by omega : i - n1 < n2)) (hch ▸ h0C)
  refine ⟨hno0, fun K hK ↦ ?_⟩
  have hK_mem : sedEpochChain r y K ω = (0, 0) := by
    have h := sedEpochChain_mem_of_sedEpochEntrance_ne_top (hK ▸ WithTop.coe_ne_top)
    rwa [hK, WithTop.untopD_coe] at h
  have hn1K : n1 < K := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
    · exact hb hK_mem
    · exact notMem_of_lt_sedEpochEntrance (hn1 ▸ WithTop.coe_lt_coe.mpr hlt) (Or.inl hK_mem)
  have hsh1_K : sedEpochChain r (sedEpochChain r y n1 ω) (K - n1) (shiftSample n1 ω) = (0, 0) := by
    rw [← sedEpochChain_shiftSample, Nat.add_sub_cancel' hn1K.le]; exact hK_mem
  have hτ2_le : sedEpochEntrance r (sedEpochChain r y n1 ω) (compactSetC lam μ₁ μ₂ r)
      (shiftSample n1 ω) ≤ WithTop.some (K - n1) := by
    rw [sedEpochEntrance_apply]; exact hittingAfter_le_of_mem (Nat.zero_le _) (hsh1_K ▸ h0C)
  rw [hn2, WithTop.coe_le_coe] at hτ2_le
  have hle_sum : n1 + n2 ≤ K := by omega
  refine ⟨hle_sum, le_antisymm ?_ ?_⟩
  · rw [sedEpochEntrance_apply]; refine hittingAfter_le_of_mem (Nat.zero_le _) ?_
    rw [← sedEpochChain_shiftSample, ← sedEpochChain_shiftSample, ← Nat.add_assoc,
      Nat.add_sub_cancel' hle_sum]
    exact hK_mem
  · by_contra hlt
    rw [not_le, sedEpochEntrance_apply, hittingAfter_lt_iff] at hlt
    obtain ⟨j, ⟨-, hj_lt⟩, hj0⟩ := hlt
    have hj_eq : sedEpochChain r y (n1 + n2 + j) ω = (0, 0) := by
      rw [Nat.add_assoc, sedEpochChain_shiftSample, sedEpochChain_shiftSample]
      exact Set.mem_singleton_iff.mp hj0
    exact notMem_of_lt_sedEpochEntrance
      (hK ▸ WithTop.coe_lt_coe.mpr (by omega : n1 + n2 + j < K)) hj_eq

private lemma sedEpochEntrance_step_decomp {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) {y : ℕ × ℕ} {ω : SystemSample} {K : ℕ}
    (hK : sedEpochEntrance r y {(0, 0)} ω = WithTop.some K) :
    ∃ n1 ≤ K,
      sedEpochEntrance r y ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω = WithTop.some n1 ∧
      (sedEpochChain r y n1 ω = (0, 0) ∨
        (sedEpochChain r y n1 ω ≠ (0, 0) ∧ ∃ n2, 0 < n2 ∧ n1 + n2 ≤ K ∧
          sedEpochEntrance r (sedEpochChain r y n1 ω) (compactSetC lam μ₁ μ₂ r)
            (shiftSample n1 ω) = WithTop.some n2 ∧
          sedEpochEntrance r (sedEpochChain r (sedEpochChain r y n1 ω) n2 (shiftSample n1 ω))
            {(0, 0)} (shiftSample n2 (shiftSample n1 ω)) = WithTop.some (K - (n1 + n2)))) := by
  have hK_mem : sedEpochChain r y K ω = (0, 0) := by
    have hm := sedEpochChain_mem_of_sedEpochEntrance_ne_top (hK ▸ WithTop.coe_ne_top)
    rwa [hK, WithTop.untopD_coe] at hm
  have hτ1_le : sedEpochEntrance r y ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω ≤
      WithTop.some K := by
    rw [sedEpochEntrance_apply]; exact hittingAfter_le_of_mem (Nat.zero_le K) (Or.inl hK_mem)
  have hτ1_ne : sedEpochEntrance r y ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hτ1_le
  obtain ⟨n1, hn1⟩ := WithTop.ne_top_iff_exists.mp hτ1_ne
  refine ⟨n1, WithTop.coe_le_coe.mp (hn1 ▸ hτ1_le), hn1.symm, ?_⟩
  by_cases hb0 : sedEpochChain r y n1 ω = (0, 0)
  · exact Or.inl hb0
  · refine Or.inr ⟨hb0, ?_⟩
    have hK_gt : n1 < K := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
      · exact hb0 hK_mem
      · exact notMem_of_lt_sedEpochEntrance (hn1.symm ▸ WithTop.coe_lt_coe.mpr hlt)
          (Or.inl hK_mem)
    have hτ2_le : sedEpochEntrance r (sedEpochChain r y n1 ω) (compactSetC lam μ₁ μ₂ r)
        (shiftSample n1 ω) ≤ WithTop.some (K - n1) := by
      rw [sedEpochEntrance_apply]; refine hittingAfter_le_of_mem (Nat.zero_le _) ?_
      rw [← sedEpochChain_shiftSample, Nat.add_sub_cancel' hK_gt.le, hK_mem]
      exact zero_mem_compactSetC hlam hμ₁ hμ₂ hstab
    have hτ2_ne : sedEpochEntrance r (sedEpochChain r y n1 ω) (compactSetC lam μ₁ μ₂ r)
        (shiftSample n1 ω) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hτ2_le
    obtain ⟨n2, hn2⟩ := WithTop.ne_top_iff_exists.mp hτ2_ne
    have hb_mem := sedEpochChain_mem_of_sedEpochEntrance_ne_top hτ1_ne
    rw [← hn1, WithTop.untopD_coe] at hb_mem
    have hb_notC := (disjoint_compactSetC_boundarySetB lam μ₁ μ₂ r).notMem_of_mem_right
      (hb_mem.elim (fun h0 ↦ absurd h0 hb0) id)
    have hn2_pos : 0 < n2 := by
      by_contra hn20
      have hm := sedEpochChain_mem_of_sedEpochEntrance_ne_top hτ2_ne
      rw [← hn2, WithTop.untopD_coe, show n2 = 0 by omega, sedEpochChain_zero] at hm
      exact hb_notC hm
    obtain ⟨hle_sum, hK'⟩ :=
      (sedEpochEntrance_zero_of_shift hlam hμ₁ hμ₂ hstab hn1.symm hb0 hn2.symm).2 K hK
    exact ⟨n2, hn2_pos, hle_sum, hn2.symm, hK'⟩

private lemma sedEpochEntrance_of_sedAttempts_true {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (N : ℕ) :
    ∀ y ω, (sedAttempts lam μ₁ μ₂ r N y ω).2 = true →
      ∃ K : ℕ, sedEpochEntrance r y {(0, 0)} ω = WithTop.some K ∧
        (sedAttempts lam μ₁ μ₂ r N y ω).1 = (epochTime K ω : ℝ) := by
  induction N with
  | zero => intro y ω h; simp at h
  | succ N ih =>
    intro y ω h; rw [sedAttempts_succ] at h ⊢; dsimp only at h ⊢
    by_cases h1 : sedEpochEntrance r y ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω = ⊤
    · simp only [h1, ↓reduceIte] at h; cases h
    · obtain ⟨n1, hn1⟩ := WithTop.ne_top_iff_exists.mp h1
      simp only [← hn1, WithTop.coe_ne_top, ↓reduceIte, WithTop.untopD_coe] at h ⊢
      by_cases hb : sedEpochChain r y n1 ω = (0, 0)
      · simp only [hb, ↓reduceIte]
        have hK1 : sedEpochEntrance r y {(0, 0)} ω = WithTop.some n1 := by
          refine le_antisymm
            (by rw [sedEpochEntrance_apply]; exact hittingAfter_le_of_mem (Nat.zero_le n1) hb)
            (not_lt.mp fun hlt ↦ ?_)
          rw [sedEpochEntrance_apply, hittingAfter_lt_iff] at hlt
          obtain ⟨i, ⟨-, hi⟩, hi0⟩ := hlt
          exact notMem_of_lt_sedEpochEntrance (hn1.symm ▸ WithTop.coe_lt_coe.mpr hi) (Or.inl hi0)
        exact ⟨n1, hK1, rfl⟩
      · simp only [hb, ↓reduceIte] at h ⊢
        by_cases h2 : sedEpochEntrance r (sedEpochChain r y n1 ω) (compactSetC lam μ₁ μ₂ r)
            (shiftSample n1 ω) = ⊤
        · simp only [h2, ↓reduceIte] at h; cases h
        · obtain ⟨n2, hn2⟩ := WithTop.ne_top_iff_exists.mp h2
          simp only [← hn2, WithTop.coe_ne_top, ↓reduceIte, WithTop.untopD_coe] at h ⊢
          have hno0 := (sedEpochEntrance_zero_of_shift hlam hμ₁ hμ₂ hstab hn1.symm hb hn2.symm).1
          obtain ⟨K', hK', hres⟩ := ih _ _ h
          have hK'_eq : sedEpochEntrance r (sedEpochChain r y (n1 + n2) ω) {(0, 0)}
              (shiftSample (n1 + n2) ω) = WithTop.some K' := by
            rwa [sedEpochChain_shiftSample, shiftSample_add]
          refine ⟨n1 + n2 + K', sedEpochEntrance_zero_eq_add hno0 hK'_eq, ?_⟩
          rw [hres, Nat.add_assoc, epochTime_add, epochTime_add, NNReal.coe_add, NNReal.coe_add]
          ring

private lemma sedAttempts_fst_le_epochTime {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (N : ℕ) :
    ∀ y ω K, sedEpochEntrance r y {(0, 0)} ω = WithTop.some K →
      (sedAttempts lam μ₁ μ₂ r N y ω).1 ≤ (epochTime K ω : ℝ) := by
  induction N with
  | zero => intro y ω K _; simp
  | succ N ih =>
    intro y ω K hK
    obtain ⟨n1, hn1K, hτ1, hcase⟩ := sedEpochEntrance_step_decomp hlam hμ₁ hμ₂ hstab hK
    rw [sedAttempts_succ]; dsimp only
    simp only [hτ1, WithTop.coe_ne_top, ↓reduceIte, WithTop.untopD_coe]
    rcases hcase with hb0 | ⟨hb0, n2, _, hle_sum, hτ2, hK'⟩
    · simp only [hb0, ↓reduceIte]; exact NNReal.coe_le_coe.mpr (monotone_epochTime ω hn1K)
    · simp only [hb0, hτ2, WithTop.coe_ne_top, ↓reduceIte, WithTop.untopD_coe]
      have hih := ih _ _ _ hK'
      have hle_tot : (epochTime n1 ω : ℝ) + (epochTime n2 (shiftSample n1 ω) : ℝ) +
          (epochTime (K - (n1 + n2)) (shiftSample n2 (shiftSample n1 ω)) : ℝ) =
          (epochTime K ω : ℝ) := by
        rw [← NNReal.coe_add, ← NNReal.coe_add, add_assoc, ← epochTime_add, ← epochTime_add,
          ← Nat.add_assoc, Nat.add_sub_cancel' hle_sum]
      linarith

private lemma sedAttempts_true_of_le_sedEpochEntrance {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (N : ℕ) :
    ∀ y ω K, K ≤ N → sedEpochEntrance r y {(0, 0)} ω = WithTop.some K →
      (sedAttempts lam μ₁ μ₂ r (N + 1) y ω).2 = true := by
  induction N with
  | zero =>
    intro y ω K hK0 hK
    obtain rfl : K = 0 := Nat.le_zero.mp hK0
    have hy0 : y = (0, 0) := by
      have hm := sedEpochChain_mem_of_sedEpochEntrance_ne_top (hK ▸ WithTop.coe_ne_top)
      rwa [hK, WithTop.untopD_coe, sedEpochChain_zero] at hm
    subst hy0
    have h0 : sedEpochEntrance r (0, 0) ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω =
        WithTop.some 0 :=
      le_antisymm (by
        rw [sedEpochEntrance_apply]; refine hittingAfter_le_of_mem le_rfl ?_
        rw [sedEpochChain_zero]; exact Or.inl rfl) bot_le
    rw [sedAttempts_succ]; dsimp only
    simp only [h0, WithTop.coe_ne_top, ↓reduceIte, WithTop.untopD_coe, sedEpochChain_zero]
  | succ N ih =>
    intro y ω K hKN hK
    obtain ⟨n1, _, hτ1, hcase⟩ := sedEpochEntrance_step_decomp hlam hμ₁ hμ₂ hstab hK
    rw [sedAttempts_succ]; dsimp only
    simp only [hτ1, WithTop.coe_ne_top, ↓reduceIte, WithTop.untopD_coe]
    rcases hcase with hb0 | ⟨hb0, n2, _, _, hτ2, hK'⟩
    · simp only [hb0, ↓reduceIte]
    · simp only [hb0, hτ2, WithTop.coe_ne_top, ↓reduceIte, WithTop.untopD_coe]
      exact ih _ _ (K - (n1 + n2)) (by omega) hK'

/-! ### 3. Geometric failure decay and almost-sure finiteness -/

private lemma ae_sedEpochEntrance_zero_union_boundarySetB_ne_top {lam μ₁ μ₂ r : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r)
    {y : ℕ × ℕ} (hy : y ∈ compactSetC lam μ₁ μ₂ r) :
    ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂),
      sedEpochEntrance r y ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω ≠ ⊤ := by
  filter_upwards [ae_epochDelta_pos_and_tendsto hlam hμ₁ hμ₂,
    ae_sedEntranceTime_zero_union_boundarySetB_ne_top hlam hμ₁ hμ₂ hstab hr hy] with
    ω ⟨hpos, hω⟩ hfin
  exact (sedEntranceTime_ne_top_iff_sedEpochEntrance_ne_top r y _ hpos hω).mp hfin

private lemma ae_stoppedShift_forall_mem {lam μ₁ μ₂ : ℝ} (r : ℝ) (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (q : ℕ × ℕ) (A : Set (ℕ × ℕ)) (s : Finset (ℕ × ℕ))
    {S : ℕ × ℕ → Set SystemSample} (hSm : ∀ z ∈ s, MeasurableSet (S z))
    (hS0 : ∀ z ∈ s, systemMeasure lam μ₁ μ₂ (S z) = 0) :
    ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂),
      let τ := sedEpochEntrance r q A
      ∀ z ∈ s, sedEpochChain r q ((τ ω).untopD 0) ω = z → τ ω ≠ ⊤ →
        shiftSample ((τ ω).untopD 0) ω ∉ S z := by
  refine (ae_ball_iff s.countable_toSet).mpr fun z hz ↦ ?_
  have hsh := measure_inter_preimage_stoppedShiftSample hlam hμ₁ hμ₂
    (isStoppingTime_sedEpochEntrance r q A)
    (measurableSet_stoppedShiftSample_event (r := r) (x := q) (A := A) (S := {z})) (hSm z hz)
  rw [hS0 z hz, mul_zero] at hsh
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hsh
  change ¬ (sedEpochChain r q ((sedEpochEntrance r q A ω).untopD 0) ω = z →
    sedEpochEntrance r q A ω ≠ ⊤ → shiftSample ((sedEpochEntrance r q A ω).untopD 0) ω ∉ S z) at hω
  push Not at hω; exact ⟨⟨hω.1, hω.2.1⟩, hω.2.2⟩

private lemma measureReal_union_le {P : Measure SystemSample} [IsFiniteMeasure P]
    (A B : Set SystemSample) : P.real (A ∪ B) ≤ P.real A + P.real B := by
  rw [measureReal_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩) (measure_union_le _ _)

private lemma sum_stoppedShift_event_le_one {lam μ₁ μ₂ r : ℝ} (q : ℕ × ℕ) (A : Set (ℕ × ℕ))
    (s : Finset (ℕ × ℕ)) :
    let P := systemMeasure lam μ₁ μ₂
    let τ := sedEpochEntrance r q A
    ∑ z ∈ s, P.real ({ω | sedEpochChain r q ((τ ω).untopD 0) ω = z} ∩ {ω | τ ω ≠ ⊤}) ≤ 1 := by
  intro P τ
  have hdisj : PairwiseDisjoint (s : Set (ℕ × ℕ)) fun z ↦
      {ω | sedEpochChain r q ((τ ω).untopD 0) ω = z} ∩ {ω | τ ω ≠ ⊤} :=
    fun z₁ _ z₂ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have hm : ∀ z ∈ s, MeasurableSet
      ({ω | sedEpochChain r q ((τ ω).untopD 0) ω = z} ∩ {ω | τ ω ≠ ⊤}) := fun z _ ↦
    ((isStoppingTime_sedEpochEntrance r q A).measurableSpace_le _
      (measurableSet_stoppedShiftSample_event (r := r) (x := q) (A := A) (S := {z}))).inter
      (isStoppingTime_sedEpochEntrance r q A).measurableSet_eq_top.compl
  rw [← measureReal_biUnion_finset hdisj hm]; exact measureReal_le_one

private lemma sum_boundary_hit_le {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) {y : ℕ × ℕ}
    (hy : y ∈ compactSetC lam μ₁ μ₂ r) :
    let P := systemMeasure lam μ₁ μ₂
    let A0 : Set (ℕ × ℕ) := {(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r
    let τ1 := sedEpochEntrance r y A0
    let Bfin := (finite_boundarySetB (lam := lam) (μ₁ := μ₁) (μ₂ := μ₂) hr).toFinset
    ∑ b ∈ Bfin, P.real ({ω | sedEpochChain r y ((τ1 ω).untopD 0) ω = b} ∩ {ω | τ1 ω ≠ ⊤}) ≤
      1 - emptyProbP lam μ₁ μ₂ r := by
  intro P A0 τ1 Bfin
  have hτ1 := isStoppingTime_sedEpochEntrance r y A0
  have hdisj : PairwiseDisjoint (Bfin : Set (ℕ × ℕ)) fun b ↦
      {ω | sedEpochChain r y ((τ1 ω).untopD 0) ω = b} ∩ {ω | τ1 ω ≠ ⊤} :=
    fun b₁ _ b₂ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have hm : ∀ b ∈ Bfin, MeasurableSet
      ({ω | sedEpochChain r y ((τ1 ω).untopD 0) ω = b} ∩ {ω | τ1 ω ≠ ⊤}) := fun b _ ↦
    (hτ1.measurableSpace_le _ (measurableSet_stoppedShiftSample_event (r := r) (x := y)
      (A := A0) (S := {b}))).inter hτ1.measurableSet_eq_top.compl
  rw [← measureReal_biUnion_finset hdisj hm]
  have hp_le := emptyProbP_le_hit_zero_before_boundary hlam hμ₁ hμ₂ hr hy
  have hdisj_0 : Disjoint
      (⋃ b ∈ Bfin, {ω | sedEpochChain r y ((τ1 ω).untopD 0) ω = b} ∩ {ω | τ1 ω ≠ ⊤})
      {ω | τ1 ω ≠ ⊤ ∧ sedEpochChain r y ((τ1 ω).untopD 0) ω = (0, 0)} :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq] at h1
      obtain ⟨b, hb_fin, heq, _⟩ := h1
      have hbB := (finite_boundarySetB hr).mem_toFinset.mp hb_fin
      rw [← heq, h2.2] at hbB
      exact (disjoint_compactSetC_boundarySetB lam μ₁ μ₂ r).notMem_of_mem_left
        (zero_mem_compactSetC hlam hμ₁ hμ₂ hstab) hbB
  have hu : P.real ((⋃ b ∈ Bfin, {ω | sedEpochChain r y ((τ1 ω).untopD 0) ω = b} ∩
        {ω | τ1 ω ≠ ⊤}) ∪
      {ω | τ1 ω ≠ ⊤ ∧ sedEpochChain r y ((τ1 ω).untopD 0) ω = (0, 0)}) ≤ 1 := measureReal_le_one
  rw [measureReal_def, measure_union hdisj_0
      (measurableSet_sedEpochEntrance_ne_top_and_mem r y A0 {(0, 0)}),
    ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), ← measureReal_def,
    ← measureReal_def] at hu
  linarith

private lemma geometric_failure_sedAttempts {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) (N : ℕ) :
    ∀ {y : ℕ × ℕ}, y ∈ compactSetC lam μ₁ μ₂ r →
      (systemMeasure lam μ₁ μ₂).real
          {ω | (sedAttempts lam μ₁ μ₂ r N y ω).2 = false} ≤
        (1 - emptyProbP lam μ₁ μ₂ r) ^ N := by
  let P := systemMeasure lam μ₁ μ₂
  let C := compactSetC lam μ₁ μ₂ r
  let B := boundarySetB lam μ₁ μ₂ r
  let A0 : Set (ℕ × ℕ) := {(0, 0)} ∪ B
  let Cfin := (finite_compactSetC (lam := lam) (μ₁ := μ₁) (μ₂ := μ₂) hr).toFinset
  let Bfin := (finite_boundarySetB (lam := lam) (μ₁ := μ₁) (μ₂ := μ₂) hr).toFinset
  let q_p := 1 - emptyProbP lam μ₁ μ₂ r
  have hp := emptyProbP_mem_Ioo (r := r) hlam hμ₁ hμ₂ hstab
  have hqp0 : 0 ≤ q_p := by dsimp only [q_p]; linarith
  induction N with
  | zero => intro y _; simp only [sedAttempts_zero, pow_zero]; exact measureReal_le_one
  | succ N ih =>
    intro y hyC
    let τ1 := sedEpochEntrance r y A0
    have hτ1 := isStoppingTime_sedEpochEntrance r y A0
    let sh1 : SystemSample → SystemSample := fun ω ↦ shiftSample ((τ1 ω).untopD 0) ω
    let E1 : ℕ × ℕ → Set SystemSample := fun b ↦
      {ω | sedEpochChain r y ((τ1 ω).untopD 0) ω = b} ∩ {ω | τ1 ω ≠ ⊤}
    let Fail2 : ℕ × ℕ → Set SystemSample := fun b ↦
      {ω1 | sedEpochEntrance r b C ω1 = ⊤} ∪
        ⋃ y' ∈ Cfin, ({ω1 | sedEpochChain r b ((sedEpochEntrance r b C ω1).untopD 0) ω1 = y'} ∩
          {ω1 | sedEpochEntrance r b C ω1 ≠ ⊤}) ∩
          (fun ω1 ↦ shiftSample ((sedEpochEntrance r b C ω1).untopD 0) ω1) ⁻¹'
            {ω2 | (sedAttempts lam μ₁ μ₂ r N y' ω2).2 = false}
    have hFail2_m : ∀ b, MeasurableSet (Fail2 b) := fun b ↦
      (isStoppingTime_sedEpochEntrance r b C).measurableSet_eq_top.union
        (MeasurableSet.iUnion fun y' ↦ MeasurableSet.iUnion fun _ ↦
          (((isStoppingTime_sedEpochEntrance r b C).measurableSpace_le _
            (measurableSet_stoppedShiftSample_event (r := r) (x := b) (A := C) (S := {y'}))).inter
            (isStoppingTime_sedEpochEntrance r b C).measurableSet_eq_top.compl).inter
          ((measurable_stoppedShiftSample (isStoppingTime_sedEpochEntrance r b C))
            (measurableSet_sedAttempts_snd_eq_false lam μ₁ μ₂ r N y')))
    have hsub_ae : {ω | (sedAttempts lam μ₁ μ₂ r (N + 1) y ω).2 = false} ⊆
        {ω | τ1 ω = ⊤} ∪ ⋃ b ∈ Bfin, E1 b ∩ sh1 ⁻¹' Fail2 b := by
      intro ω hω; rw [mem_ofPred_eq, sedAttempts_succ] at hω; dsimp only at hω
      by_cases h1 : τ1 ω = ⊤
      · exact Or.inl h1
      · refine Or.inr ?_
        have hmemA := sedEpochChain_mem_of_sedEpochEntrance_ne_top h1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1] at hω
        have hb0 : sedEpochChain r y ((τ1 ω).untopD 0) ω ≠ (0, 0) := by
          intro h0; rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h] at hω; cases hω
        refine mem_biUnion ((finite_boundarySetB hr).mem_toFinset.mpr
          (hmemA.elim (fun h0 ↦ absurd h0 hb0) id)) ⟨⟨rfl, h1⟩, ?_⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb0] at hω
        set b := sedEpochChain r y ((τ1 ω).untopD 0) ω
        by_cases h2 : sedEpochEntrance r b C (sh1 ω) = ⊤
        · exact Or.inl h2
        · refine Or.inr ?_
          have hy'C := sedEpochChain_mem_of_sedEpochEntrance_ne_top h2
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2] at hω
          exact mem_biUnion ((finite_compactSetC hr).mem_toFinset.mpr hy'C) ⟨⟨rfl, h2⟩, hω⟩
    have hFail2_le : ∀ b ∈ Bfin, P.real (Fail2 b) ≤ q_p ^ N := fun b _ ↦ by
      let τ2 := sedEpochEntrance r b C
      have hτ2 := isStoppingTime_sedEpochEntrance r b C
      let sh2 : SystemSample → SystemSample := fun ω1 ↦ shiftSample ((τ2 ω1).untopD 0) ω1
      let E2 : ℕ × ℕ → Set SystemSample := fun y' ↦
        {ω1 | sedEpochChain r b ((τ2 ω1).untopD 0) ω1 = y'} ∩ {ω1 | τ2 ω1 ≠ ⊤}
      have htop2 : P {ω1 | τ2 ω1 = ⊤} = 0 := by
        simpa [P, τ2, C] using
          ae_iff.mp (ae_sedEpochEntrance_compactSetC_ne_top hlam hμ₁ hμ₂ hstab hr b)
      have hterm : ∀ y' ∈ Cfin,
          P.real (E2 y' ∩ sh2 ⁻¹' {ω2 | (sedAttempts lam μ₁ μ₂ r N y' ω2).2 = false}) ≤
            P.real (E2 y') * q_p ^ N := fun y' hy'_fin ↦ by
        have hsh := measure_inter_preimage_stoppedShiftSample hlam hμ₁ hμ₂ hτ2
          (measurableSet_stoppedShiftSample_event (r := r) (x := b) (A := C) (S := {y'}))
          (measurableSet_sedAttempts_snd_eq_false lam μ₁ μ₂ r N y')
        have hsh' : P (E2 y' ∩ sh2 ⁻¹' {ω2 | (sedAttempts lam μ₁ μ₂ r N y' ω2).2 = false}) =
            P (E2 y') * P {ω2 | (sedAttempts lam μ₁ μ₂ r N y' ω2).2 = false} := by
          simpa only [E2, sh2, mem_singleton_iff] using hsh
        rw [measureReal_def, hsh', ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
        exact mul_le_mul_of_nonneg_left (ih ((finite_compactSetC hr).mem_toFinset.mp hy'_fin))
          measureReal_nonneg
      have hU2_le : P.real (⋃ y' ∈ Cfin, E2 y' ∩
            sh2 ⁻¹' {ω2 | (sedAttempts lam μ₁ μ₂ r N y' ω2).2 = false}) ≤ q_p ^ N := by
        refine (measureReal_biUnion_finset_le Cfin _).trans ((Finset.sum_le_sum hterm).trans ?_)
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right (sum_stoppedShift_event_le_one b C Cfin)
          (pow_nonneg hqp0 N)).trans_eq (one_mul _)
      have htop_real : P.real {ω1 | τ2 ω1 = ⊤} = 0 := by
        rw [measureReal_def, htop2, ENNReal.toReal_zero]
      linarith [measureReal_union_le (P := P) {ω1 | τ2 ω1 = ⊤} (⋃ y' ∈ Cfin, E2 y' ∩
        sh2 ⁻¹' {ω2 | (sedAttempts lam μ₁ μ₂ r N y' ω2).2 = false})]
    have htop1 : P {ω | τ1 ω = ⊤} = 0 := by
      simpa [P, τ1, A0] using ae_iff.mp (ae_sedEpochEntrance_zero_union_boundarySetB_ne_top
        hlam hμ₁ hμ₂ hstab hr hyC)
    have htop1_real : P.real {ω | τ1 ω = ⊤} = 0 := by
      rw [measureReal_def, htop1, ENNReal.toReal_zero]
    have hterm1 : ∀ b ∈ Bfin, P.real (E1 b ∩ sh1 ⁻¹' Fail2 b) ≤ P.real (E1 b) * q_p ^ N :=
      fun b hb ↦ by
        have hsh := measure_inter_preimage_stoppedShiftSample hlam hμ₁ hμ₂ hτ1
          (measurableSet_stoppedShiftSample_event (r := r) (x := y) (A := A0) (S := {b}))
          (hFail2_m b)
        have hsh' : P (E1 b ∩ sh1 ⁻¹' Fail2 b) = P (E1 b) * P (Fail2 b) := by
          simpa only [E1, sh1, mem_singleton_iff] using hsh
        rw [measureReal_def, hsh', ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
        exact mul_le_mul_of_nonneg_left (hFail2_le b hb) measureReal_nonneg
    calc
      P.real {ω | (sedAttempts lam μ₁ μ₂ r (N + 1) y ω).2 = false}
          ≤ P.real {ω | τ1 ω = ⊤} + P.real (⋃ b ∈ Bfin, E1 b ∩ sh1 ⁻¹' Fail2 b) :=
            (measureReal_mono hsub_ae (measure_ne_top P _)).trans (measureReal_union_le _ _)
      _ ≤ 0 + ∑ b ∈ Bfin, P.real (E1 b ∩ sh1 ⁻¹' Fail2 b) := by
            rw [htop1_real]; gcongr; exact measureReal_biUnion_finset_le Bfin _
      _ ≤ ∑ b ∈ Bfin, P.real (E1 b) * q_p ^ N := by rw [zero_add]; exact Finset.sum_le_sum hterm1
      _ = (∑ b ∈ Bfin, P.real (E1 b)) * q_p ^ N := (Finset.sum_mul _ _ _).symm
      _ ≤ q_p * q_p ^ N :=
            mul_le_mul_of_nonneg_right (sum_boundary_hit_le hlam hμ₁ hμ₂ hstab hr hyC)
              (pow_nonneg hqp0 N)
      _ = q_p ^ (N + 1) := (pow_succ' q_p N).symm

private lemma ae_sedEpochEntrance_zero_ne_top_of_mem_compactSetC {lam μ₁ μ₂ r : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r)
    {y : ℕ × ℕ} (hy : y ∈ compactSetC lam μ₁ μ₂ r) :
    ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), sedEpochEntrance r y {(0, 0)} ω ≠ ⊤ := by
  let P := systemMeasure lam μ₁ μ₂
  let q_p := 1 - emptyProbP lam μ₁ μ₂ r
  have hp := emptyProbP_mem_Ioo (r := r) hlam hμ₁ hμ₂ hstab
  have hqp0 : 0 ≤ q_p := by dsimp only [q_p]; linarith
  have hqp1 : q_p < 1 := by dsimp only [q_p]; linarith
  have htop_le : ∀ N : ℕ, P.real {ω | sedEpochEntrance r y {(0, 0)} ω = ⊤} ≤ q_p ^ N :=
    fun N ↦ (measureReal_mono (fun ω hω ↦ by
      change (sedAttempts lam μ₁ μ₂ r N y ω).2 = false
      by_contra htrue
      obtain ⟨K, hK, -⟩ := sedEpochEntrance_of_sedAttempts_true hlam hμ₁ hμ₂ hstab N y ω
        (Bool.eq_true_of_not_eq_false htrue)
      exact WithTop.coe_ne_top (hK.symm.trans hω)) (measure_ne_top P _)).trans
      (geometric_failure_sedAttempts hlam hμ₁ hμ₂ hstab hr N hy)
  have hzero : P.real {ω | sedEpochEntrance r y {(0, 0)} ω = ⊤} = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hqp0 hqp1) (Filter.Eventually.of_forall htop_le))
      measureReal_nonneg
  exact ae_iff.mpr (by
    simpa only [ne_eq, not_not] using (measureReal_eq_zero_iff (measure_ne_top P _)).mp hzero)

/-- Starting from any initial state $q \in \mathbb{N}^2$, the discrete-epoch entrance time
`sedEpochEntrance r q {(0, 0)}` into $(0, 0)$ is finite almost surely under positive rates,
$\lambda < \mu_1 + \mu_2$, and $r > 0$. -/
theorem ae_sedEpochEntrance_zero_ne_top {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) (q : ℕ × ℕ) :
    ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), sedEpochEntrance r q {(0, 0)} ω ≠ ⊤ := by
  let C := compactSetC lam μ₁ μ₂ r
  let Cfin := (finite_compactSetC (lam := lam) (μ₁ := μ₁) (μ₂ := μ₂) hr).toFinset
  have hae_z := ae_stoppedShift_forall_mem r hlam hμ₁ hμ₂ q C Cfin
    (S := fun z ↦ {ω1 | sedEpochEntrance r z {(0, 0)} ω1 = ⊤})
    (fun z _ ↦ (isStoppingTime_sedEpochEntrance r z {(0, 0)}).measurableSet_eq_top)
    (fun z hz ↦ by
      have hzC : z ∈ C := (finite_compactSetC hr).mem_toFinset.mp hz
      simpa using ae_iff.mp
        (ae_sedEpochEntrance_zero_ne_top_of_mem_compactSetC hlam hμ₁ hμ₂ hstab hr hzC))
  filter_upwards [ae_sedEpochEntrance_compactSetC_ne_top hlam hμ₁ hμ₂ hstab hr q, hae_z] with
    ω hC hsh
  have hzC := sedEpochChain_mem_of_sedEpochEntrance_ne_top hC
  have hne := hsh _ ((finite_compactSetC hr).mem_toFinset.mpr hzC) rfl hC
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
  have hmem0 : sedEpochChain r (sedEpochChain r q ((sedEpochEntrance r q C ω).untopD 0) ω) m
      (shiftSample ((sedEpochEntrance r q C ω).untopD 0) ω) = (0, 0) := by
    have h := sedEpochChain_mem_of_sedEpochEntrance_ne_top hne; rwa [← hm, WithTop.untopD_coe] at h
  exact ne_top_of_le_ne_top WithTop.coe_ne_top (by
    rw [sedEpochEntrance_apply]
    exact hittingAfter_le_of_mem (Nat.zero_le _) (by rw [sedEpochChain_shiftSample]; exact hmem0))

/-- Starting from any initial state $q \in \mathbb{N}^2$, the continuous-time entrance time
`sedEntranceTime r q {(0, 0)}` into $(0, 0)$ is finite almost surely under positive rates,
$\lambda < \mu_1 + \mu_2$, and $r > 0$. -/
theorem ae_sedEntranceTime_zero_ne_top {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) (q : ℕ × ℕ) :
    ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), sedEntranceTime r q {(0, 0)} ω ≠ ⊤ := by
  filter_upwards [ae_epochDelta_pos_and_tendsto hlam hμ₁ hμ₂,
    ae_sedEpochEntrance_zero_ne_top hlam hμ₁ hμ₂ hstab hr q] with ω ⟨hpos, hω⟩ hfin
  exact (sedEntranceTime_ne_top_iff_sedEpochEntrance_ne_top r q _ hpos hω).mpr hfin

/-- Under positive rates, subcritical load $\lambda < \mu_1 + \mu_2$, and $0 < \mu_{\min} <
\mu_{\max}$, every $\mathrm{LASED}$ episode start epoch $H_k^{\mathrm{ep}}$ ($k \ge 1$) is
almost surely finite under `systemMeasure lam μ₁ μ₂`. -/
theorem ae_episodeStartEpoch_ne_top {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin) (hMinMax : μMin < μMax)
    (α : ℕ → ℕ) :
    ∀ k ≥ 1, ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), episodeStartEpoch μMin μMax α k ω ≠ ⊤ :=
  ae_episodeStartEpoch_ne_top_of_sedEpochEntrance hlam hμ₁ hμ₂ hMin hMinMax α
    fun _ hr q ↦ ae_sedEpochEntrance_zero_ne_top hlam hμ₁ hμ₂ hstab hr q

/-! ### 4. First- and second-moment bounds on $\mathcal{C}_r$ and passage to $N \to \infty$ -/

private lemma boundaryXi_nonneg {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) : 0 ≤ boundaryXi lam μ₁ μ₂ r := by
  let q : ℕ × ℕ := (0, ⌊kappaBound lam μ₁ μ₂ r⌋₊ + 1)
  have hk : 0 < kappaBound lam μ₁ μ₂ r :=
    (by norm_num : (0 : ℝ) < 8).trans (eight_lt_kappaBound (r := r) hlam hμ₁ hμ₂ hstab)
  have hqB : q ∈ boundarySetB lam μ₁ μ₂ r := by
    rw [mem_boundarySetB_iff]
    have hfl := Nat.lt_floor_add_one (kappaBound lam μ₁ μ₂ r)
    have hfl_le : (⌊kappaBound lam μ₁ μ₂ r⌋₊ : ℝ) ≤ kappaBound lam μ₁ μ₂ r := Nat.floor_le hk.le
    refine ⟨?_, ?_⟩ <;> simp only [q, Nat.cast_zero, mul_zero, zero_add, Nat.cast_add,
      Nat.cast_one] <;> linarith [le_max_right r 1]
  exact (lyapunovPhi_nonneg hr.le q).trans (lyapunovPhi_le_boundaryXi hr hqB)

private lemma map_stoppedShiftSample_restrict_eq {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) {τ : SystemSample → WithTop ℕ}
    (hτ : IsStoppingTime epochFiltration τ) {A : Set SystemSample}
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    ((systemMeasure lam μ₁ μ₂).restrict (A ∩ {ω | τ ω ≠ ⊤})).map
        (fun ω ↦ shiftSample ((τ ω).untopD 0) ω) =
      systemMeasure lam μ₁ μ₂ (A ∩ {ω | τ ω ≠ ⊤}) • systemMeasure lam μ₁ μ₂ := by
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply (measurable_stoppedShiftSample hτ) hB,
    Measure.restrict_apply (measurable_stoppedShiftSample hτ hB), Set.inter_comm,
    measure_inter_preimage_stoppedShiftSample hlam hμ₁ hμ₂ hτ hA hB, smul_apply, smul_eq_mul]

private lemma integral_indicator_stoppedShiftSample {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) {τ : SystemSample → WithTop ℕ}
    (hτ : IsStoppingTime epochFiltration τ) {A : Set SystemSample}
    (hA : MeasurableSet[hτ.measurableSpace] A) {f : SystemSample → ℝ}
    (hf_int : Integrable f (systemMeasure lam μ₁ μ₂)) :
    Integrable ((A ∩ {ω | τ ω ≠ ⊤}).indicator
        (fun ω ↦ f (shiftSample ((τ ω).untopD 0) ω))) (systemMeasure lam μ₁ μ₂) ∧
      ∫ ω, (A ∩ {ω | τ ω ≠ ⊤}).indicator
          (fun ω ↦ f (shiftSample ((τ ω).untopD 0) ω)) ω ∂(systemMeasure lam μ₁ μ₂) =
        (systemMeasure lam μ₁ μ₂).real (A ∩ {ω | τ ω ≠ ⊤}) *
          ∫ ω, f ω ∂(systemMeasure lam μ₁ μ₂) := by
  let P := systemMeasure lam μ₁ μ₂
  let E := A ∩ {ω | τ ω ≠ ⊤}
  let sh : SystemSample → SystemSample := fun ω ↦ shiftSample ((τ ω).untopD 0) ω
  have hE_m : MeasurableSet E := (hτ.measurableSpace_le _ hA).inter hτ.measurableSet_eq_top.compl
  have hmap := map_stoppedShiftSample_restrict_eq hlam hμ₁ hμ₂ hτ hA
  have hf_map_int : Integrable f ((P.restrict E).map sh) := by
    rw [hmap]; exact hf_int.smul_measure (measure_ne_top P E)
  have hf_on : IntegrableOn (f ∘ sh) E P :=
    (integrable_map_measure hf_map_int.aestronglyMeasurable
      (measurable_stoppedShiftSample hτ).aemeasurable).mp hf_map_int
  refine ⟨(integrable_indicator_iff hE_m).mpr hf_on, ?_⟩
  rw [integral_indicator hE_m]
  change ∫ ω in E, f (sh ω) ∂P = P.real E * ∫ ω, f ω ∂P
  rw [← integral_map (measurable_stoppedShiftSample hτ).aemeasurable
      hf_map_int.aestronglyMeasurable, hmap, integral_smul_measure, smul_eq_mul, measureReal_def]

private lemma finset_sum_indicator_eq_of_mem {α : Type*} (s : Finset α)
    {D : α → Set SystemSample} (hdisj : PairwiseDisjoint (s : Set α) D)
    (F : α → SystemSample → ℝ) {a : α} {ω : SystemSample} (ha : a ∈ s) (hω : ω ∈ D a) :
    ∑ x ∈ s, (D x).indicator (F x) ω = F a ω := by
  rw [Finset.sum_eq_single a (fun x hx hxa ↦
    Set.indicator_of_notMem ((hdisj hx ha hxa).notMem_of_mem_right hω) (F x))
    (fun hna ↦ absurd ha hna), Set.indicator_of_mem hω]

private lemma indicator_sum_sq {ι : Type*} (s : Finset ι) (D : ι → Set SystemSample)
    (hdisj : PairwiseDisjoint (s : Set ι) D) (F : ι → SystemSample → ℝ) (ω : SystemSample) :
    (∑ i ∈ s, (D i).indicator (F i) ω) ^ 2 =
      ∑ i ∈ s, (D i).indicator (fun ω' ↦ F i ω' ^ 2) ω := by
  classical
  by_cases hex : ∃ i ∈ s, ω ∈ D i
  · obtain ⟨i, hi, hωi⟩ := hex
    rw [finset_sum_indicator_eq_of_mem s hdisj F hi hωi,
      finset_sum_indicator_eq_of_mem s hdisj (fun j ω' ↦ F j ω' ^ 2) hi hωi]
  · push Not at hex
    rw [Finset.sum_eq_zero (fun j hj ↦ Set.indicator_of_notMem (hex j hj) (F j)),
      Finset.sum_eq_zero (fun j hj ↦ Set.indicator_of_notMem (hex j hj) (fun ω' ↦ F j ω' ^ 2)),
      sq, mul_zero]

private lemma disjoint_indicator_stoppedShift_bounds {lam μ₁ μ₂ : ℝ} (r : ℝ) (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) {q : ℕ × ℕ} {A : Set (ℕ × ℕ)} {s : Finset (ℕ × ℕ)}
    {F : ℕ × ℕ → SystemSample → ℝ} {c₁ c₂ α : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hF : ∀ z ∈ s, Integrable (F z) (systemMeasure lam μ₁ μ₂) ∧
      Integrable (fun ω ↦ F z ω ^ 2) (systemMeasure lam μ₁ μ₂) ∧
      (∫ ω, F z ω ∂(systemMeasure lam μ₁ μ₂) ≤ c₁) ∧
      (∫ ω, F z ω ^ 2 ∂(systemMeasure lam μ₁ μ₂) ≤ c₂))
    (hsum_le : ∑ z ∈ s, (systemMeasure lam μ₁ μ₂).real
      ({ω | sedEpochChain r q ((sedEpochEntrance r q A ω).untopD 0) ω = z} ∩
        {ω | sedEpochEntrance r q A ω ≠ ⊤}) ≤ α) :
    let P := systemMeasure lam μ₁ μ₂
    let τ := sedEpochEntrance r q A
    let E : ℕ × ℕ → Set SystemSample := fun z ↦
      {ω | sedEpochChain r q ((τ ω).untopD 0) ω = z} ∩ {ω | τ ω ≠ ⊤}
    let G : SystemSample → ℝ :=
      fun ω ↦ ∑ z ∈ s, (E z).indicator (fun ω' ↦ F z (shiftSample ((τ ω').untopD 0) ω')) ω
    Integrable G P ∧ Integrable (fun ω ↦ G ω ^ 2) P ∧
      (∫ ω, G ω ∂P ≤ α * c₁) ∧ (∫ ω, G ω ^ 2 ∂P ≤ α * c₂) := by
  intro P τ E G
  have hτ := isStoppingTime_sedEpochEntrance r q A
  have hdisj : PairwiseDisjoint (s : Set (ℕ × ℕ)) E := fun z₁ _ z₂ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have hterms : ∀ z ∈ s,
      Integrable ((E z).indicator (fun ω' ↦ F z (shiftSample ((τ ω').untopD 0) ω'))) P ∧
      Integrable ((E z).indicator (fun ω' ↦ F z (shiftSample ((τ ω').untopD 0) ω') ^ 2)) P ∧
      (∫ ω, (E z).indicator (fun ω' ↦ F z (shiftSample ((τ ω').untopD 0) ω')) ω ∂P ≤
        P.real (E z) * c₁) ∧
      (∫ ω, (E z).indicator (fun ω' ↦ F z (shiftSample ((τ ω').untopD 0) ω') ^ 2) ω ∂P ≤
        P.real (E z) * c₂) := fun z hz ↦ by
    obtain ⟨hi1, hi2, h1, h2⟩ := hF z hz
    have hAm := measurableSet_stoppedShiftSample_event (r := r) (x := q) (A := A) (S := {z})
    obtain ⟨hi1', hint1⟩ := integral_indicator_stoppedShiftSample hlam hμ₁ hμ₂ hτ hAm hi1
    obtain ⟨hi2', hint2⟩ := integral_indicator_stoppedShiftSample hlam hμ₁ hμ₂ hτ hAm hi2
    exact ⟨hi1', hi2', hint1.symm ▸ mul_le_mul_of_nonneg_left h1 measureReal_nonneg,
      hint2.symm ▸ mul_le_mul_of_nonneg_left h2 measureReal_nonneg⟩
  have hG_sq_eq : (fun ω ↦ G ω ^ 2) = fun ω ↦
      ∑ z ∈ s, (E z).indicator (fun ω' ↦ F z (shiftSample ((τ ω').untopD 0) ω') ^ 2) ω :=
    funext fun ω ↦ indicator_sum_sq s E hdisj _ ω
  have hG_int : Integrable G P := integrable_finsetSum s fun z hz ↦ (hterms z hz).1
  have hG_sq_int : Integrable (fun ω ↦ G ω ^ 2) P := by
    rw [hG_sq_eq]; exact integrable_finsetSum s fun z hz ↦ (hterms z hz).2.1
  have h1st : ∫ ω, G ω ∂P ≤ α * c₁ := by
    dsimp only [G]; rw [integral_finsetSum s fun z hz ↦ (hterms z hz).1]
    refine (Finset.sum_le_sum fun z hz ↦ (hterms z hz).2.2.1).trans ?_
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsum_le hc₁
  have h2nd : ∫ ω, G ω ^ 2 ∂P ≤ α * c₂ := by
    rw [hG_sq_eq, integral_finsetSum s fun z hz ↦ (hterms z hz).2.1]
    refine (Finset.sum_le_sum fun z hz ↦ (hterms z hz).2.2.2).trans ?_
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsum_le hc₂
  exact ⟨hG_int, hG_sq_int, h1st, h2nd⟩

private lemma sqrt_integral_add_sq_le {P : Measure SystemSample}
    {U V : SystemSample → ℝ} (hU_m : AEStronglyMeasurable U P)
    (hV_m : AEStronglyMeasurable V P) (hU2 : Integrable (fun ω ↦ U ω ^ 2) P)
    (hV2 : Integrable (fun ω ↦ V ω ^ 2) P) :
    Integrable (fun ω ↦ (U ω + V ω) ^ 2) P ∧
      Real.sqrt (∫ ω, (U ω + V ω) ^ 2 ∂P) ≤
        Real.sqrt (∫ ω, U ω ^ 2 ∂P) + Real.sqrt (∫ ω, V ω ^ 2 ∂P) := by
  have hUV_int : Integrable (fun ω ↦ U ω * V ω) P := by
    refine ((hU2.add hV2).div_const 2).mono' (hU_m.mul hV_m)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    rcases le_total 0 (U ω * V ω) with h | h
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (U ω - V ω)]
    · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (U ω + V ω)]
  have hsum2_int : Integrable (fun ω ↦ (U ω + V ω) ^ 2) P :=
    ((hU2.add (hUV_int.const_mul 2)).add hV2).congr (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.add_apply, Pi.mul_apply]; ring)
  set A := ∫ ω, U ω ^ 2 ∂P
  set B := ∫ ω, V ω ^ 2 ∂P
  set C := ∫ ω, U ω * V ω ∂P
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have ht1 : Integrable (fun ω ↦ t ^ 2 * U ω ^ 2) P := hU2.const_mul (t ^ 2)
    have ht2 : Integrable (fun ω ↦ 2 * t * (U ω * V ω)) P := hUV_int.const_mul (2 * t)
    have h12 : Integrable (fun ω ↦ t ^ 2 * U ω ^ 2 - 2 * t * (U ω * V ω)) P :=
      (ht1.sub ht2).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hnn : 0 ≤ ∫ ω, (t * U ω - V ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have heq : (fun ω ↦ (t * U ω - V ω) ^ 2) =
        fun ω ↦ (t ^ 2 * U ω ^ 2 - 2 * t * (U ω * V ω)) + V ω ^ 2 := funext fun _ ↦ by ring
    rw [heq, integral_add h12 hV2, integral_sub ht1 ht2,
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hCS : C ≤ Real.sqrt A * Real.sqrt B := by
    rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
    · have hC0 : C = 0 := by
        by_contra hne
        have hq := hquad ((B + 1) / (2 * C))
        rw [← hA_eq, mul_zero, zero_sub] at hq
        have h1 : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp
        linarith
      rw [hC0]; positivity
    · have hq := hquad (C / A)
      have h1 : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by field_simp; ring
      rw [h1] at hq
      have hC2 : C ^ 2 ≤ A * B := by
        rw [mul_comm A B]; exact (div_le_iff₀ hA_pos).mp (by linarith : C ^ 2 / A ≤ B)
      rw [← Real.sqrt_mul hA0]; exact Real.le_sqrt_of_sq_le hC2
  have hsum_eq : ∫ ω, (U ω + V ω) ^ 2 ∂P = A + 2 * C + B := by
    have hUV2 : Integrable (fun ω ↦ 2 * (U ω * V ω)) P := hUV_int.const_mul 2
    have h12 : Integrable (fun ω ↦ U ω ^ 2 + 2 * (U ω * V ω)) P :=
      (hU2.add hUV2).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have heq : (fun ω ↦ (U ω + V ω) ^ 2) =
        fun ω ↦ (U ω ^ 2 + 2 * (U ω * V ω)) + V ω ^ 2 := funext fun _ ↦ by ring
    rw [heq, integral_add h12 hV2, integral_add hU2 hUV2, integral_const_mul]
  refine ⟨hsum2_int, ?_⟩
  rw [hsum_eq, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt A + Real.sqrt B)]
  exact Real.sqrt_le_sqrt (by nlinarith [Real.sq_sqrt hA0, Real.sq_sqrt hB0, hCS])

private lemma sedAttempts_moments_compactSetC {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) (N : ℕ) :
    let P := systemMeasure lam μ₁ μ₂
    let q_p := 1 - emptyProbP lam μ₁ μ₂ r
    let M₁ := 2 * hitStepEll lam μ₁ μ₂ r * Real.exp (lam * hitStepEll lam μ₁ μ₂ r)
    let B₁ := 2 * (driftConstA lam μ₁ μ₂ r)⁻¹ * Real.sqrt (boundaryXi lam μ₁ μ₂ r)
    let M₂ := Real.sqrt (8 * hitStepEll lam μ₁ μ₂ r ^ 2 *
      Real.exp (2 * lam * hitStepEll lam μ₁ μ₂ r))
    let B₂ := Real.sqrt (4 * (driftConstA lam μ₁ μ₂ r)⁻¹ ^ 2 * boundaryXi lam μ₁ μ₂ r)
    ∀ {y : ℕ × ℕ}, y ∈ compactSetC lam μ₁ μ₂ r →
      Integrable (fun ω ↦ (sedAttempts lam μ₁ μ₂ r N y ω).1) P ∧
      Integrable (fun ω ↦ (sedAttempts lam μ₁ μ₂ r N y ω).1 ^ 2) P ∧
      (∫ ω, (sedAttempts lam μ₁ μ₂ r N y ω).1 ∂P ≤
        (∑ i ∈ Finset.range N, q_p ^ i) * (M₁ + B₁)) ∧
      (Real.sqrt (∫ ω, (sedAttempts lam μ₁ μ₂ r N y ω).1 ^ 2 ∂P) ≤
        (∑ i ∈ Finset.range N, (Real.sqrt q_p) ^ i) * (M₂ + B₂)) := by
  intro P q_p M₁ B₁ M₂ B₂
  let C := compactSetC lam μ₁ μ₂ r
  let B := boundarySetB lam μ₁ μ₂ r
  let A0 : Set (ℕ × ℕ) := {(0, 0)} ∪ B
  let Cfin := (finite_compactSetC (lam := lam) (μ₁ := μ₁) (μ₂ := μ₂) hr).toFinset
  let Bfin := (finite_boundarySetB (lam := lam) (μ₁ := μ₁) (μ₂ := μ₂) hr).toFinset
  have ha := driftConstA_pos hμ₁ hμ₂ hstab hr
  have hell := hitStepEll_pos (r := r) hlam hμ₁ hμ₂ hstab
  have hxi := boundaryXi_nonneg hlam hμ₁ hμ₂ hstab hr
  have hp := emptyProbP_mem_Ioo (r := r) hlam hμ₁ hμ₂ hstab
  have hqp0 : 0 ≤ q_p := by dsimp only [q_p]; linarith
  have hqp1 : q_p ≤ 1 := by dsimp only [q_p]; linarith
  have hM₁0 : 0 ≤ M₁ := by positivity
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hM₂0 : 0 ≤ M₂ := Real.sqrt_nonneg _
  have hB₂0 : 0 ≤ B₂ := Real.sqrt_nonneg _
  induction N with
  | zero =>
    intro y _
    have h0 : (fun ω ↦ (sedAttempts lam μ₁ μ₂ r 0 y ω).1) = fun _ ↦ (0 : ℝ) :=
      funext fun ω ↦ congrArg Prod.fst (sedAttempts_zero lam μ₁ μ₂ r y ω)
    have h0sq : (fun ω ↦ (sedAttempts lam μ₁ μ₂ r 0 y ω).1 ^ 2) = fun _ ↦ (0 : ℝ) :=
      funext fun ω ↦ by rw [sedAttempts_zero]; ring
    have hi0 : Integrable (fun _ : SystemSample ↦ (0 : ℝ)) P := integrable_zero _ _ _
    simp only [h0, h0sq, integral_zero, hi0, Finset.range_zero, Finset.sum_empty,
      zero_mul, Real.sqrt_zero, le_refl, and_self]
  | succ N ih =>
    intro y hyC
    let τ1 := sedEpochEntrance r y A0
    let sh1 : SystemSample → SystemSample := fun ω ↦ shiftSample ((τ1 ω).untopD 0) ω
    let E1 : ℕ × ℕ → Set SystemSample := fun b ↦
      {ω | sedEpochChain r y ((τ1 ω).untopD 0) ω = b} ∩ {ω | τ1 ω ≠ ⊤}
    have hE1_disj : PairwiseDisjoint (Bfin : Set (ℕ × ℕ)) E1 := fun b₁ _ b₂ _ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    let T0B : SystemSample → ℝ :=
      fun ω ↦ (((sedEntranceTime r y A0 ω).untopD 0 : ℝ≥0) : ℝ)
    let T_C : (ℕ × ℕ) → SystemSample → ℝ :=
      fun b ω1 ↦ (((sedEntranceTime r b C ω1).untopD 0 : ℝ≥0) : ℝ)
    let U2 : SystemSample → ℝ := fun ω ↦ ∑ b ∈ Bfin, (E1 b).indicator (fun ω ↦ T_C b (sh1 ω)) ω
    let g3 : (ℕ × ℕ) → SystemSample → ℝ := fun b ω1 ↦
      ∑ y' ∈ Cfin,
        ({ω1' | sedEpochChain r b ((sedEpochEntrance r b C ω1').untopD 0) ω1' = y'} ∩
          {ω1' | sedEpochEntrance r b C ω1' ≠ ⊤}).indicator
            (fun ω1' ↦ (sedAttempts lam μ₁ μ₂ r N y'
              (shiftSample ((sedEpochEntrance r b C ω1').untopD 0) ω1')).1) ω1
    let U3 : SystemSample → ℝ := fun ω ↦ ∑ b ∈ Bfin, (E1 b).indicator (fun ω ↦ g3 b (sh1 ω)) ω
    have hT0B := lem_bnd_hit_0B hlam hμ₁ hμ₂ hstab hr hyC
    have hsum_E1 := sum_boundary_hit_le hlam hμ₁ hμ₂ hstab hr hyC
    have hTC_bnd : ∀ b ∈ Bfin, Integrable (T_C b) P ∧ Integrable (fun ω ↦ T_C b ω ^ 2) P ∧
        (∫ ω, T_C b ω ∂P ≤ B₁) ∧ (∫ ω, T_C b ω ^ 2 ∂P ≤ B₂ ^ 2) := fun b hb ↦ by
      have hbB := (finite_boundarySetB hr).mem_toFinset.mp hb
      obtain ⟨hi1, hi2, h1, h2⟩ := lem_hitting_time_finite_moments hlam hμ₁ hμ₂ hstab hr b
      have hphi := lyapunovPhi_le_boundaryXi (lam := lam) (μ₁ := μ₁) (μ₂ := μ₂) hr hbB
      have hb2_sq : B₂ ^ 2 = 4 * (driftConstA lam μ₁ μ₂ r)⁻¹ ^ 2 * boundaryXi lam μ₁ μ₂ r :=
        Real.sq_sqrt (by positivity)
      exact ⟨hi1, hi2, h1.trans (by dsimp only [B₁]; gcongr),
        by rw [hb2_sq]; exact h2.trans (by gcongr)⟩
    obtain ⟨hU2_int, hU2_sq_int, hU2_1st_q, hU2_2nd_q⟩ :=
      disjoint_indicator_stoppedShift_bounds r hlam hμ₁ hμ₂ (q := y) (A := A0) (s := Bfin)
        hB₁0 (sq_nonneg B₂) hTC_bnd hsum_E1
    have hU2_1st : ∫ ω, U2 ω ∂P ≤ B₁ :=
      hU2_1st_q.trans ((mul_le_mul_of_nonneg_right hqp1 hB₁0).trans_eq (one_mul B₁))
    have hU2_2nd : Real.sqrt (∫ ω, U2 ω ^ 2 ∂P) ≤ B₂ :=
      Real.sqrt_le_iff.mpr ⟨hB₂0,
        hU2_2nd_q.trans ((mul_le_mul_of_nonneg_right hqp1 (sq_nonneg B₂)).trans_eq (one_mul _))⟩
    let S₁ := (∑ i ∈ Finset.range N, q_p ^ i) * (M₁ + B₁)
    let S₂ := (∑ i ∈ Finset.range N, (Real.sqrt q_p) ^ i) * (M₂ + B₂)
    have hS₁0 : 0 ≤ S₁ := by positivity
    have hg3_bnd : ∀ b ∈ Bfin, Integrable (g3 b) P ∧ Integrable (fun ω1 ↦ g3 b ω1 ^ 2) P ∧
        (∫ ω1, g3 b ω1 ∂P ≤ S₁) ∧ (∫ ω1, g3 b ω1 ^ 2 ∂P ≤ S₂ ^ 2) := fun b _ ↦ by
      have h := disjoint_indicator_stoppedShift_bounds r hlam hμ₁ hμ₂ (q := b) (A := C) (s := Cfin)
        (F := fun y' ω2 ↦ (sedAttempts lam μ₁ μ₂ r N y' ω2).1) hS₁0 (sq_nonneg S₂)
        (fun y' hy' ↦ by
          obtain ⟨hi1, hi2, h1, h2⟩ := ih ((finite_compactSetC hr).mem_toFinset.mp hy')
          exact ⟨hi1, hi2, h1, (Real.sqrt_le_iff.mp h2).2⟩)
        (sum_stoppedShift_event_le_one b C Cfin)
      rw [one_mul, one_mul] at h; exact h
    obtain ⟨hU3_int, hU3_sq_int, hU3_1st, hU3_2nd_sq⟩ :=
      disjoint_indicator_stoppedShift_bounds r hlam hμ₁ hμ₂ (q := y) (A := A0) (s := Bfin)
        hS₁0 (sq_nonneg S₂) hg3_bnd hsum_E1
    have hU3_2nd : Real.sqrt (∫ ω, U3 ω ^ 2 ∂P) ≤ Real.sqrt q_p * S₂ := by
      refine (Real.sqrt_le_sqrt hU3_2nd_sq).trans_eq ?_
      rw [Real.sqrt_mul hqp0, Real.sqrt_sq (by positivity)]
    have hS0_τ2 : ∀ b ∈ Bfin, P {ω1 | sedEpochEntrance r b C ω1 = ⊤} = 0 := fun b _ ↦ by
      simpa [P, C] using ae_iff.mp
        (ae_sedEpochEntrance_compactSetC_ne_top hlam hμ₁ hμ₂ hstab hr b)
    have hae_τ2 := ae_stoppedShift_forall_mem r hlam hμ₁ hμ₂ y A0 Bfin
      (S := fun b ↦ {ω1 | sedEpochEntrance r b C ω1 = ⊤})
      (fun b _ ↦ (isStoppingTime_sedEpochEntrance r b C).measurableSet_eq_top) hS0_τ2
    have hae_eq : (fun ω ↦ (sedAttempts lam μ₁ μ₂ r (N + 1) y ω).1) =ᵐ[P]
        fun ω ↦ T0B ω + U2 ω + U3 ω := by
      filter_upwards [ae_epochDelta_pos_and_tendsto hlam hμ₁ hμ₂,
        ae_sedEpochEntrance_zero_union_boundarySetB_ne_top hlam hμ₁ hμ₂ hstab hr hyC,
        hae_τ2] with ω ⟨hpos, hω⟩ hτ1_ne hτ2_all
      obtain ⟨n1, hn1⟩ := WithTop.ne_top_iff_exists.mp hτ1_ne
      have ht1_eq : (epochTime ((τ1 ω).untopD 0) ω : ℝ) = T0B ω := by
        have heq := (sedEntranceTime_eq_epochTime_of_sedEpochEntrance_eq r y A0 hpos hω hn1.symm).1
        dsimp only [T0B, τ1, A0]; rw [← hn1, WithTop.untopD_coe, heq, WithTop.untopD_coe]
      rw [sedAttempts_succ]; dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hτ1_ne]
      by_cases hb0 : sedEpochChain r y ((τ1 ω).untopD 0) ω = (0, 0)
      · have hnotB : ∀ b ∈ Bfin, ω ∉ E1 b := fun b hb hmem ↦ by
          have hbB := (finite_boundarySetB hr).mem_toFinset.mp hb
          rw [← hmem.1, hb0] at hbB
          exact (disjoint_compactSetC_boundarySetB lam μ₁ μ₂ r).notMem_of_mem_left
            (zero_mem_compactSetC hlam hμ₁ hμ₂ hstab) hbB
        have hU2_0 : U2 ω = 0 :=
          Finset.sum_eq_zero fun b hb ↦ Set.indicator_of_notMem (hnotB b hb) _
        have hU3_0 : U3 ω = 0 :=
          Finset.sum_eq_zero fun b hb ↦ Set.indicator_of_notMem (hnotB b hb) _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hb0 h, ht1_eq, hU2_0, hU3_0, add_zero, add_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb0]
        set b := sedEpochChain r y ((τ1 ω).untopD 0) ω
        have hbB := (sedEpochChain_mem_of_sedEpochEntrance_ne_top hτ1_ne).elim
          (fun h0 ↦ absurd h0 hb0) id
        have hbin := (finite_boundarySetB hr).mem_toFinset.mpr hbB
        have hE1_in : ω ∈ E1 b := ⟨rfl, hτ1_ne⟩
        have hτ2_ne : sedEpochEntrance r b C (sh1 ω) ≠ ⊤ := hτ2_all b hbin rfl hτ1_ne
        obtain ⟨n2, hn2⟩ := WithTop.ne_top_iff_exists.mp hτ2_ne
        have hsh1_pos : ∀ k, 0 < epochDelta k (sh1 ω) := fun k ↦ by
          dsimp only [sh1]; rw [epochDelta_shiftSample]; exact hpos _
        have ht2_eq : (epochTime ((sedEpochEntrance r b C (sh1 ω)).untopD 0) (sh1 ω) : ℝ) =
            T_C b (sh1 ω) := by
          have heq := (sedEntranceTime_eq_epochTime_of_sedEpochEntrance_eq r b C hsh1_pos
            (tendsto_epochTime_shiftSample hω _) hn2.symm).1
          dsimp only [T_C]; rw [← hn2, WithTop.untopD_coe, heq, WithTop.untopD_coe]
        have hy'in := (finite_compactSetC hr).mem_toFinset.mpr
          (sedEpochChain_mem_of_sedEpochEntrance_ne_top hτ2_ne)
        have hU2_eq : U2 ω = T_C b (sh1 ω) :=
          finset_sum_indicator_eq_of_mem Bfin hE1_disj (fun b' ω' ↦ T_C b' (sh1 ω')) hbin hE1_in
        have hU3_eq : U3 ω = (sedAttempts lam μ₁ μ₂ r N
            (sedEpochChain r b ((sedEpochEntrance r b C (sh1 ω)).untopD 0) (sh1 ω))
            (shiftSample ((sedEpochEntrance r b C (sh1 ω)).untopD 0) (sh1 ω))).1 := by
          dsimp only [U3]
          rw [finset_sum_indicator_eq_of_mem Bfin hE1_disj (fun b' ω' ↦ g3 b' (sh1 ω')) hbin hE1_in]
          dsimp only [g3]
          let E2 : ℕ × ℕ → Set SystemSample := fun y'' ↦
            {ω1' | sedEpochChain r b ((sedEpochEntrance r b C ω1').untopD 0) ω1' = y''} ∩
              {ω1' | sedEpochEntrance r b C ω1' ≠ ⊤}
          have hE2_disj : PairwiseDisjoint (Cfin : Set (ℕ × ℕ)) E2 := fun y₁ _ y₂ _ hne ↦
            Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
          set y' := sedEpochChain r b ((sedEpochEntrance r b C (sh1 ω)).untopD 0) (sh1 ω)
          exact finset_sum_indicator_eq_of_mem Cfin hE2_disj _ hy'in ⟨rfl, hτ2_ne⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hτ2_ne, ht1_eq, ht2_eq, hU2_eq, hU3_eq]
    have hae_sq_eq : (fun ω ↦ (sedAttempts lam μ₁ μ₂ r (N + 1) y ω).1 ^ 2) =ᵐ[P]
        fun ω ↦ (T0B ω + U2 ω + U3 ω) ^ 2 := hae_eq.mono fun _ hω ↦ by dsimp only at hω ⊢; rw [hω]
    have h12_int : Integrable (fun ω ↦ T0B ω + U2 ω) P :=
      (hT0B.2.1.add hU2_int).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hm12 := sqrt_integral_add_sq_le hT0B.2.1.aestronglyMeasurable
      hU2_int.aestronglyMeasurable hT0B.2.2.1 hU2_sq_int
    have hm123 := sqrt_integral_add_sq_le h12_int.aestronglyMeasurable
      hU3_int.aestronglyMeasurable hm12.1 hU3_sq_int
    have h1st_le : ∫ ω, (sedAttempts lam μ₁ μ₂ r (N + 1) y ω).1 ∂P ≤
        (∑ i ∈ Finset.range (N + 1), q_p ^ i) * (M₁ + B₁) := by
      have hq_sum : ∑ i ∈ Finset.range (N + 1), q_p ^ i =
          1 + q_p * ∑ i ∈ Finset.range N, q_p ^ i := by
        rw [Finset.sum_range_succ', pow_zero]; simp_rw [pow_succ', ← Finset.mul_sum]; ring
      rw [integral_congr_ae hae_eq, integral_add h12_int hU3_int, integral_add hT0B.2.1 hU2_int,
        hq_sum]
      linarith [hT0B.2.2.2.1, hU2_1st, hU3_1st]
    have h2nd_le : Real.sqrt (∫ ω, (sedAttempts lam μ₁ μ₂ r (N + 1) y ω).1 ^ 2 ∂P) ≤
        (∑ i ∈ Finset.range (N + 1), (Real.sqrt q_p) ^ i) * (M₂ + B₂) := by
      have h1_le : Real.sqrt (∫ ω, T0B ω ^ 2 ∂P) ≤ M₂ := Real.sqrt_le_iff.mpr ⟨hM₂0, by
        rw [Real.sq_sqrt (by positivity)]; exact hT0B.2.2.2.2⟩
      have hq_sum : ∑ i ∈ Finset.range (N + 1), (Real.sqrt q_p) ^ i =
          1 + Real.sqrt q_p * ∑ i ∈ Finset.range N, (Real.sqrt q_p) ^ i := by
        rw [Finset.sum_range_succ', pow_zero]; simp_rw [pow_succ', ← Finset.mul_sum]; ring
      rw [integral_congr_ae hae_sq_eq, hq_sum]
      have htot := hm123.2.trans (add_le_add (hm12.2.trans (add_le_add h1_le hU2_2nd)) hU3_2nd)
      dsimp only [S₂] at htot; linarith
    exact ⟨(h12_int.add hU3_int).congr hae_eq.symm, hm123.1.congr hae_sq_eq.symm, h1st_le, h2nd_le⟩

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, r ^ i ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hmul : (1 - r) * ∑ i ∈ Finset.range N, r ^ i = 1 - r ^ N := by
    have h := mul_geom_sum r N; linarith
  have hle1 : (1 - r) * ∑ i ∈ Finset.range N, r ^ i ≤ 1 := by
    rw [hmul]; linarith [pow_nonneg hr0 N]
  rw [← mul_one ((1 - r)⁻¹)]; exact (le_inv_mul_iff₀ h1r).mpr hle1

private lemma lintegral_pow_le_of_sedAttempts {lam μ₁ μ₂ r : ℝ} {y : ℕ × ℕ} (k : ℕ)
    {T0 : SystemSample → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hT0_m : Measurable T0) (hT0_nn : ∀ ω, 0 ≤ T0 ω)
    (hae_sup : ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂),
      (∀ N : ℕ, (sedAttempts lam μ₁ μ₂ r N y ω).1 ≤ T0 ω) ∧
        ∃ N : ℕ, (sedAttempts lam μ₁ μ₂ r N y ω).1 = T0 ω)
    (hN : ∀ N : ℕ, Integrable (fun ω ↦ (sedAttempts lam μ₁ μ₂ r N y ω).1 ^ k)
      (systemMeasure lam μ₁ μ₂) ∧
      ∫ ω, (sedAttempts lam μ₁ μ₂ r N y ω).1 ^ k ∂(systemMeasure lam μ₁ μ₂) ≤ c) :
    Integrable (fun ω ↦ T0 ω ^ k) (systemMeasure lam μ₁ μ₂) ∧
      ∫ ω, T0 ω ^ k ∂(systemMeasure lam μ₁ μ₂) ≤ c := by
  let P := systemMeasure lam μ₁ μ₂
  let g : ℕ → SystemSample → ℝ≥0∞ :=
    fun N ω ↦ ENNReal.ofReal ((sedAttempts lam μ₁ μ₂ r N y ω).1 ^ k)
  have hg_m : ∀ N, Measurable (g N) := fun N ↦
    ((measurable_sedAttempts_fst lam μ₁ μ₂ r N y).pow_const k).ennreal_ofReal
  have hg_mono : Monotone g := fun _ _ hN_le ω ↦ ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (sedAttempts_fst_nonneg lam μ₁ μ₂ r _ y ω)
      (sedAttempts_fst_mono lam μ₁ μ₂ r y ω hN_le) k)
  have hcongr : (fun ω ↦ ENNReal.ofReal (T0 ω ^ k)) =ᵐ[P] fun ω ↦ ⨆ N : ℕ, g N ω := by
    filter_upwards [hae_sup] with ω ⟨hle, N, hN_eq⟩
    exact le_antisymm (by simpa [g, hN_eq] using le_iSup (fun n ↦ g n ω) N)
      (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (sedAttempts_fst_nonneg lam μ₁ μ₂ r n y ω) (hle n) k))
  have h_lint : ∫⁻ ω, ENNReal.ofReal (T0 ω ^ k) ∂P ≤ ENNReal.ofReal c := by
    rw [lintegral_congr_ae hcongr, lintegral_iSup hg_m hg_mono]
    refine iSup_le fun N ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hN N).1 (Filter.Eventually.of_forall fun ω ↦
      pow_nonneg (sedAttempts_fst_nonneg lam μ₁ μ₂ r N y ω) k)]
    exact ENNReal.ofReal_le_ofReal (hN N).2
  have h_int : Integrable (fun ω ↦ T0 ω ^ k) P := ⟨(hT0_m.pow_const k).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦
      pow_nonneg (hT0_nn ω) k)]
    exact h_lint.trans_lt ENNReal.ofReal_lt_top⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h_int
    (Filter.Eventually.of_forall fun ω ↦ pow_nonneg (hT0_nn ω) k)] at h_lint
  exact ⟨h_int, (ENNReal.ofReal_le_ofReal_iff hc).mp h_lint⟩

private lemma return_time_moments_compactSetC {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) {y : ℕ × ℕ}
    (hy : y ∈ compactSetC lam μ₁ μ₂ r) :
    let P := systemMeasure lam μ₁ μ₂
    let T0 : SystemSample → ℝ :=
      fun ω ↦ (((sedEntranceTime r y {(0, 0)} ω).untopD 0 : ℝ≥0) : ℝ)
    let M₁ := 2 * hitStepEll lam μ₁ μ₂ r * Real.exp (lam * hitStepEll lam μ₁ μ₂ r)
    let B₁ := 2 * (driftConstA lam μ₁ μ₂ r)⁻¹ * Real.sqrt (boundaryXi lam μ₁ μ₂ r)
    let M₂_sq := 8 * hitStepEll lam μ₁ μ₂ r ^ 2 * Real.exp (2 * lam * hitStepEll lam μ₁ μ₂ r)
    let B₂_sq := 4 * (driftConstA lam μ₁ μ₂ r)⁻¹ ^ 2 * boundaryXi lam μ₁ μ₂ r
    Integrable T0 P ∧ Integrable (fun ω ↦ T0 ω ^ 2) P ∧
      (∫ ω, T0 ω ∂P ≤ (emptyProbP lam μ₁ μ₂ r)⁻¹ * (M₁ + B₁)) ∧
      (∫ ω, T0 ω ^ 2 ∂P ≤ 8 * (emptyProbP lam μ₁ μ₂ r)⁻¹ ^ 2 * (M₂_sq + B₂_sq)) := by
  intro P T0 M₁ B₁ M₂_sq B₂_sq
  let p := emptyProbP lam μ₁ μ₂ r
  let q_p := 1 - p
  have ha := driftConstA_pos hμ₁ hμ₂ hstab hr
  have hell := hitStepEll_pos (r := r) hlam hμ₁ hμ₂ hstab
  have hxi := boundaryXi_nonneg hlam hμ₁ hμ₂ hstab hr
  have hp := emptyProbP_mem_Ioo (r := r) hlam hμ₁ hμ₂ hstab
  have hp0 := hp.1
  have hqp0 : 0 ≤ q_p := by dsimp only [q_p]; linarith
  have hqp1 : q_p < 1 := by dsimp only [q_p]; linarith
  have hsqp0 : 0 ≤ Real.sqrt q_p := Real.sqrt_nonneg _
  have hsqp1 : Real.sqrt q_p < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have h1q : (1 - Real.sqrt q_p)⁻¹ ≤ 2 * p⁻¹ := by
    have hdiff_pos : 0 < 1 - Real.sqrt q_p := sub_pos.mpr hsqp1
    have hprod : (1 - Real.sqrt q_p) * (1 + Real.sqrt q_p) = p := by
      have hsq : Real.sqrt q_p ^ 2 = q_p := Real.sq_sqrt hqp0
      dsimp only [q_p] at hsq ⊢; linarith
    have hle2 : 1 + Real.sqrt q_p ≤ 2 := by linarith [hsqp1.le]
    rw [inv_le_iff_one_le_mul₀ hdiff_pos]
    calc 1 = (1 - Real.sqrt q_p) * (1 + Real.sqrt q_p) * p⁻¹ := by
            rw [hprod, mul_inv_cancel₀ hp.1.ne']
      _ ≤ (1 - Real.sqrt q_p) * 2 * p⁻¹ := by gcongr
      _ = 2 * p⁻¹ * (1 - Real.sqrt q_p) := by ring
  have hN_bnds : ∀ N : ℕ,
      (Integrable (fun ω ↦ (sedAttempts lam μ₁ μ₂ r N y ω).1) P ∧
        ∫ ω, (sedAttempts lam μ₁ μ₂ r N y ω).1 ∂P ≤ p⁻¹ * (M₁ + B₁)) ∧
      (Integrable (fun ω ↦ (sedAttempts lam μ₁ μ₂ r N y ω).1 ^ 2) P ∧
        ∫ ω, (sedAttempts lam μ₁ μ₂ r N y ω).1 ^ 2 ∂P ≤ 8 * p⁻¹ ^ 2 * (M₂_sq + B₂_sq)) :=
    fun N ↦ by
      obtain ⟨hi1, hi2, h1, h2⟩ := sedAttempts_moments_compactSetC hlam hμ₁ hμ₂ hstab hr N hy
      have h1' : ∫ ω, (sedAttempts lam μ₁ μ₂ r N y ω).1 ∂P ≤ p⁻¹ * (M₁ + B₁) := by
        have hg := geom_sum_le_inv hqp0 hqp1 N
        rw [show (1 - q_p) = p from by dsimp only [q_p]; ring] at hg
        exact h1.trans (mul_le_mul_of_nonneg_right hg (by positivity))
      have h2_rt : Real.sqrt (∫ ω, (sedAttempts lam μ₁ μ₂ r N y ω).1 ^ 2 ∂P) ≤
          2 * p⁻¹ * (Real.sqrt M₂_sq + Real.sqrt B₂_sq) :=
        h2.trans (mul_le_mul_of_nonneg_right ((geom_sum_le_inv hsqp0 hsqp1 N).trans h1q)
          (by positivity))
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2_rt 2
      rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
      have hadd2 : (Real.sqrt M₂_sq + Real.sqrt B₂_sq) ^ 2 ≤ 2 * (M₂_sq + B₂_sq) := by
        nlinarith [two_mul_le_add_sq (Real.sqrt M₂_sq) (Real.sqrt B₂_sq),
          Real.sq_sqrt (by positivity : 0 ≤ M₂_sq), Real.sq_sqrt (by positivity : 0 ≤ B₂_sq)]
      refine ⟨⟨hi1, h1'⟩, hi2, hsq.trans ?_⟩
      calc (2 * p⁻¹ * (Real.sqrt M₂_sq + Real.sqrt B₂_sq)) ^ 2
          = 4 * p⁻¹ ^ 2 * (Real.sqrt M₂_sq + Real.sqrt B₂_sq) ^ 2 := by ring
        _ ≤ 4 * p⁻¹ ^ 2 * (2 * (M₂_sq + B₂_sq)) := by gcongr
        _ = 8 * p⁻¹ ^ 2 * (M₂_sq + B₂_sq) := by ring
  have hae_sup : ∀ᵐ ω ∂P, (∀ N : ℕ, (sedAttempts lam μ₁ μ₂ r N y ω).1 ≤ T0 ω) ∧
      ∃ N : ℕ, (sedAttempts lam μ₁ μ₂ r N y ω).1 = T0 ω := by
    filter_upwards [ae_epochDelta_pos_and_tendsto hlam hμ₁ hμ₂,
      ae_sedEpochEntrance_zero_ne_top_of_mem_compactSetC hlam hμ₁ hμ₂ hstab hr hy] with
      ω ⟨hpos, hω⟩ hfin
    obtain ⟨K, hK⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hT0_eq : T0 ω = (epochTime K ω : ℝ) := by
      have heq := (sedEntranceTime_eq_epochTime_of_sedEpochEntrance_eq r y {(0, 0)}
        hpos hω hK.symm).1
      dsimp only [T0]; rw [heq, WithTop.untopD_coe]
    refine ⟨fun N ↦ hT0_eq ▸ sedAttempts_fst_le_epochTime hlam hμ₁ hμ₂ hstab N y ω K hK.symm,
      K + 1, ?_⟩
    have htrue := sedAttempts_true_of_le_sedEpochEntrance hlam hμ₁ hμ₂ hstab K y ω K le_rfl hK.symm
    obtain ⟨K', hK', hres⟩ := sedEpochEntrance_of_sedAttempts_true hlam hμ₁ hμ₂ hstab (K + 1) y ω
      htrue
    rw [hres, WithTop.coe_inj.mp (hK'.symm.trans hK.symm), ← hT0_eq]
  have h1 := lintegral_pow_le_of_sedAttempts (c := p⁻¹ * (M₁ + B₁)) 1 (by positivity)
    (measurable_untopD_sedEntranceTime r y {(0, 0)}) (fun _ ↦ NNReal.coe_nonneg _) hae_sup
    fun N ↦ by simpa only [pow_one] using (hN_bnds N).1
  have h2 := lintegral_pow_le_of_sedAttempts (c := 8 * p⁻¹ ^ 2 * (M₂_sq + B₂_sq)) 2
    (by positivity) (measurable_untopD_sedEntranceTime r y {(0, 0)})
    (fun _ ↦ NNReal.coe_nonneg _) hae_sup fun N ↦ (hN_bnds N).2
  have h1_int : Integrable T0 P := by simpa only [pow_one] using h1.1
  have h1_bnd : ∫ ω, T0 ω ∂P ≤ p⁻¹ * (M₁ + B₁) := by simpa only [pow_one] using h1.2
  exact ⟨h1_int, h2.1, h1_bnd, h2.2⟩

/-! ### 5. Explicit moment bounds `lem_E_B_bnd` for arbitrary initial states -/

/-- **Return-time first and second moment bounds**: for any initial
queue state $q \in \mathbb{N}^2$ under positive rates, subcritical load $\lambda < \mu_1 + \mu_2$,
and $r > 0$, the origin entrance time $T_{(0, 0)}$ is almost surely finite, square-integrable, and
bounded in first and second moment by `betaBound lam μ₁ μ₂ r q` and `gammaBound lam μ₁ μ₂ r q`. -/
theorem lem_E_B_bnd {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hstab : lam < μ₁ + μ₂) (hr : 0 < r) (q : ℕ × ℕ) :
    let T0 : SystemSample → ℝ :=
      fun ω ↦ (((sedEntranceTime r q {(0, 0)} ω).untopD 0 : ℝ≥0) : ℝ)
    (∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), sedEntranceTime r q {(0, 0)} ω ≠ ⊤) ∧
      Integrable T0 (systemMeasure lam μ₁ μ₂) ∧
      Integrable (fun ω ↦ T0 ω ^ 2) (systemMeasure lam μ₁ μ₂) ∧
      (∫ ω, T0 ω ∂(systemMeasure lam μ₁ μ₂) ≤ betaBound lam μ₁ μ₂ r q) ∧
      (∫ ω, T0 ω ^ 2 ∂(systemMeasure lam μ₁ μ₂) ≤ gammaBound lam μ₁ μ₂ r q) := by
  intro T0
  let P := systemMeasure lam μ₁ μ₂
  let C := compactSetC lam μ₁ μ₂ r
  let Cfin := (finite_compactSetC (lam := lam) (μ₁ := μ₁) (μ₂ := μ₂) hr).toFinset
  let τC := sedEpochEntrance r q C
  let shC : SystemSample → SystemSample := fun ω ↦ shiftSample ((τC ω).untopD 0) ω
  let EC : ℕ × ℕ → Set SystemSample := fun z ↦
    {ω | sedEpochChain r q ((τC ω).untopD 0) ω = z} ∩ {ω | τC ω ≠ ⊤}
  have hEC_disj : PairwiseDisjoint (Cfin : Set (ℕ × ℕ)) EC := fun z₁ _ z₂ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  let T_C : SystemSample → ℝ := fun ω ↦ (((sedEntranceTime r q C ω).untopD 0 : ℝ≥0) : ℝ)
  let T0_z : (ℕ × ℕ) → SystemSample → ℝ :=
    fun z ω1 ↦ (((sedEntranceTime r z {(0, 0)} ω1).untopD 0 : ℝ≥0) : ℝ)
  let R_tail : SystemSample → ℝ := fun ω ↦ ∑ z ∈ Cfin, (EC z).indicator (fun ω ↦ T0_z z (shC ω)) ω
  let R₁ := (emptyProbP lam μ₁ μ₂ r)⁻¹ *
    (2 * hitStepEll lam μ₁ μ₂ r * Real.exp (lam * hitStepEll lam μ₁ μ₂ r) +
      2 * (driftConstA lam μ₁ μ₂ r)⁻¹ * Real.sqrt (boundaryXi lam μ₁ μ₂ r))
  let R₂ := 8 * (emptyProbP lam μ₁ μ₂ r)⁻¹ ^ 2 *
    (8 * hitStepEll lam μ₁ μ₂ r ^ 2 * Real.exp (2 * lam * hitStepEll lam μ₁ μ₂ r) +
      4 * (driftConstA lam μ₁ μ₂ r)⁻¹ ^ 2 * boundaryXi lam μ₁ μ₂ r)
  have ha := driftConstA_pos hμ₁ hμ₂ hstab hr
  have hell := hitStepEll_pos (r := r) hlam hμ₁ hμ₂ hstab
  have hxi := boundaryXi_nonneg hlam hμ₁ hμ₂ hstab hr
  have hp := emptyProbP_mem_Ioo (r := r) hlam hμ₁ hμ₂ hstab
  have hp0 := hp.1
  have hR₁0 : 0 ≤ R₁ := by positivity
  have hR₂0 : 0 ≤ R₂ := by positivity
  have hTC := lem_hitting_time_finite_moments hlam hμ₁ hμ₂ hstab hr q
  obtain ⟨hR_int, hR_sq_int, hR_1st, hR_2nd⟩ :=
    disjoint_indicator_stoppedShift_bounds r hlam hμ₁ hμ₂ (q := q) (A := C) (s := Cfin)
      (F := T0_z) (c₁ := R₁) (c₂ := R₂) (α := 1) hR₁0 hR₂0
      (fun z hz ↦ return_time_moments_compactSetC hlam hμ₁ hμ₂ hstab hr
        ((finite_compactSetC hr).mem_toFinset.mp hz))
      (sum_stoppedShift_event_le_one q C Cfin)
  rw [one_mul] at hR_1st hR_2nd
  have hS0_z : ∀ z ∈ Cfin, P {ω1 | sedEpochEntrance r z {(0, 0)} ω1 = ⊤} = 0 := fun z hz ↦ by
    simpa [P] using ae_iff.mp (ae_sedEpochEntrance_zero_ne_top_of_mem_compactSetC
      hlam hμ₁ hμ₂ hstab hr ((finite_compactSetC hr).mem_toFinset.mp hz))
  have hae_z_fin := ae_stoppedShift_forall_mem r hlam hμ₁ hμ₂ q C Cfin
    (S := fun z ↦ {ω1 | sedEpochEntrance r z {(0, 0)} ω1 = ⊤})
    (fun z _ ↦ (isStoppingTime_sedEpochEntrance r z {(0, 0)}).measurableSet_eq_top) hS0_z
  have hae_eq : T0 =ᵐ[P] fun ω ↦ T_C ω + R_tail ω := by
    filter_upwards [ae_epochDelta_pos_and_tendsto hlam hμ₁ hμ₂,
      ae_sedEpochEntrance_compactSetC_ne_top hlam hμ₁ hμ₂ hstab hr q,
      hae_z_fin] with ω ⟨hpos, hω⟩ hτC_ne hz_fin
    obtain ⟨nC, hnC⟩ := WithTop.ne_top_iff_exists.mp hτC_ne
    have hzin := (finite_compactSetC hr).mem_toFinset.mpr
      (sedEpochChain_mem_of_sedEpochEntrance_ne_top hτC_ne)
    have hEC_in : ω ∈ EC (sedEpochChain r q ((τC ω).untopD 0) ω) := ⟨rfl, hτC_ne⟩
    have htail_ne := hz_fin _ hzin rfl hτC_ne
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htail_ne
    have h0C : (0, 0) ∈ C := zero_mem_compactSetC hlam hμ₁ hμ₂ hstab
    have hno0 : ∀ i < nC, sedEpochChain r q i ω ≠ (0, 0) := fun i hi hi0 ↦
      notMem_of_lt_sedEpochEntrance (hnC.symm ▸ WithTop.coe_lt_coe.mpr hi) (hi0 ▸ h0C)
    have hm' : sedEpochEntrance r (sedEpochChain r q nC ω) {(0, 0)} (shiftSample nC ω) =
        WithTop.some m := by
      dsimp only [shC, τC, C] at hm; simpa only [← hnC, WithTop.untopD_coe] using hm.symm
    have hEnt0 := sedEpochEntrance_zero_eq_add hno0 hm'
    have hT0_eq : T0 ω = (epochTime (nC + m) ω : ℝ) := by
      have heq := (sedEntranceTime_eq_epochTime_of_sedEpochEntrance_eq r q {(0, 0)}
        hpos hω hEnt0).1
      dsimp only [T0]; rw [heq, WithTop.untopD_coe]
    have hTC_eq : T_C ω = (epochTime nC ω : ℝ) := by
      have heq := (sedEntranceTime_eq_epochTime_of_sedEpochEntrance_eq r q C hpos hω hnC.symm).1
      dsimp only [T_C]; rw [heq, WithTop.untopD_coe]
    have hshC_pos : ∀ k, 0 < epochDelta k (shC ω) := fun k ↦ by
      dsimp only [shC]; rw [epochDelta_shiftSample]; exact hpos _
    have hT0z_eq : T0_z (sedEpochChain r q ((τC ω).untopD 0) ω) (shC ω) =
        (epochTime m (shC ω) : ℝ) := by
      have heq := (sedEntranceTime_eq_epochTime_of_sedEpochEntrance_eq r
        (sedEpochChain r q ((τC ω).untopD 0) ω) {(0, 0)} hshC_pos
        (tendsto_epochTime_shiftSample hω _) hm.symm).1
      dsimp only [T0_z]; rw [heq, WithTop.untopD_coe]
    have hR_eq : R_tail ω = (epochTime m (shC ω) : ℝ) := by
      rw [show R_tail ω = ∑ z ∈ Cfin, (EC z).indicator (fun ω' ↦ T0_z z (shC ω')) ω from rfl,
        finset_sum_indicator_eq_of_mem Cfin hEC_disj (fun z ω' ↦ T0_z z (shC ω')) hzin hEC_in,
        hT0z_eq]
    rw [hT0_eq, hTC_eq, hR_eq]; dsimp only [shC, τC, C]
    rw [← hnC, WithTop.untopD_coe, ← NNReal.coe_add, ← epochTime_add]
  have hae_sq_eq : (fun ω ↦ T0 ω ^ 2) =ᵐ[P] fun ω ↦ (T_C ω + R_tail ω) ^ 2 :=
    hae_eq.mono fun _ hω ↦ by dsimp only at hω ⊢; rw [hω]
  have hsum_sq_int : Integrable (fun ω ↦ (T_C ω + R_tail ω) ^ 2) P :=
    ((hTC.2.1.const_mul 2).add (hR_sq_int.const_mul 2)).mono'
      ((hTC.1.aestronglyMeasurable.add hR_int.aestronglyMeasurable).pow 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
        nlinarith [sq_nonneg (T_C ω - R_tail ω)])
  have h1st : ∫ ω, T0 ω ∂P ≤ betaBound lam μ₁ μ₂ r q := by
    rw [integral_congr_ae hae_eq, integral_add hTC.1 hR_int]
    exact add_le_add hTC.2.2.1 hR_1st
  have h2nd : ∫ ω, T0 ω ^ 2 ∂P ≤ gammaBound lam μ₁ μ₂ r q := by
    have h2_int : Integrable (fun ω ↦ 2 * T_C ω ^ 2 + 2 * R_tail ω ^ 2) P :=
      ((hTC.2.1.const_mul 2).add (hR_sq_int.const_mul 2)).congr
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hmono := integral_mono hsum_sq_int h2_int fun ω ↦ by
      nlinarith [sq_nonneg (T_C ω - R_tail ω)]
    rw [integral_congr_ae hae_sq_eq]
    rw [integral_add (hTC.2.1.const_mul 2) (hR_sq_int.const_mul 2), integral_const_mul,
      integral_const_mul] at hmono
    have h2nd_rhs : 2 * ∫ ω, T_C ω ^ 2 ∂P + 2 * ∫ ω, R_tail ω ^ 2 ∂P ≤
        gammaBound lam μ₁ μ₂ r q := by
      have h_le : 2 * ∫ ω, T_C ω ^ 2 ∂P + 2 * ∫ ω, R_tail ω ^ 2 ∂P ≤
          2 * (4 * (driftConstA lam μ₁ μ₂ r)⁻¹ ^ 2 * lyapunovPhi r q) + 2 * R₂ := by
        linarith [hTC.2.2.2, hR_2nd]
      refine h_le.trans_eq ?_
      dsimp only [R₂]
      change 2 * (4 * (driftConstA lam μ₁ μ₂ r)⁻¹ ^ 2 * lyapunovPhi r q) +
          2 * (8 * (emptyProbP lam μ₁ μ₂ r)⁻¹ ^ 2 *
            (8 * hitStepEll lam μ₁ μ₂ r ^ 2 * Real.exp (2 * lam * hitStepEll lam μ₁ μ₂ r) +
              4 * (driftConstA lam μ₁ μ₂ r)⁻¹ ^ 2 * boundaryXi lam μ₁ μ₂ r)) =
        8 * (driftConstA lam μ₁ μ₂ r)⁻¹ ^ 2 * lyapunovPhi r q +
          16 * (emptyProbP lam μ₁ μ₂ r)⁻¹ ^ 2 *
            (8 * hitStepEll lam μ₁ μ₂ r ^ 2 * Real.exp (2 * lam * hitStepEll lam μ₁ μ₂ r) +
              4 * (driftConstA lam μ₁ μ₂ r)⁻¹ ^ 2 * boundaryXi lam μ₁ μ₂ r)
      ring
    exact hmono.trans h2nd_rhs
  exact ⟨ae_sedEntranceTime_zero_ne_top hlam hμ₁ hμ₂ hstab hr q,
    (hTC.1.add hR_int).congr hae_eq.symm, hsum_sq_int.congr hae_sq_eq.symm, h1st, h2nd⟩

/-! ### 6. Busy-cycle return epoch finiteness and square-integrability -/

private lemma ae_sedFirstArrivalEpoch_add_one_ne_top {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), sedFirstArrivalEpoch ω + 1 ≠ ⊤ := by
  filter_upwards [ae_sedFirstArrivalEpoch_ne_top hlam hμ₁ hμ₂] with ω hne
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
  rw [← hk]; exact WithTop.coe_ne_top

/-- Under positive rates, subcritical load $\lambda < \mu_1 + \mu_2$, and $r > 0$, the discrete
busy-cycle completion epoch `sedBusyEpochReturn r` is finite almost surely. -/
theorem ae_sedBusyEpochReturn_ne_top {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) :
    ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), sedBusyEpochReturn r ω ≠ ⊤ := by
  have hmp_arr := measurePreserving_stoppedShiftSample hlam hμ₁ hμ₂
    isStoppingTime_sedFirstArrivalEpoch_add_one
    (ae_sedFirstArrivalEpoch_add_one_ne_top hlam hμ₁ hμ₂)
  have hae_ret := hmp_arr.quasiMeasurePreserving.ae
    (ae_sedEpochEntrance_zero_ne_top hlam hμ₁ hμ₂ hstab hr (sedFirstArrivalState r))
  filter_upwards [ae_sedFirstArrivalEpoch_ne_top hlam hμ₁ hμ₂, hae_ret] with ω hfin hret
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hτ_eq : (sedFirstArrivalEpoch ω + 1).untopD 0 = k + 1 := by rw [← hk]; rfl
  rw [hτ_eq] at hret
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hret
  rw [sedBusyEpochReturn_def, ite_eq_right_iff.mpr fun h ↦ absurd h hfin, ← hk,
    WithTop.untopD_coe, ← hm]
  exact WithTop.coe_ne_top

/-- Under positive rates, subcritical load $\lambda < \mu_1 + \mu_2$, and $r > 0$, the first
busy-cycle return duration `(epochTime ((sedBusyEpochReturn r ω).untopD 0) ω : ℝ)` is integrable
and square-integrable under `systemMeasure lam μ₁ μ₂`. -/
theorem integrable_sedBusyEpochTime_and_sq {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) :
    Integrable (fun ω ↦ (epochTime ((sedBusyEpochReturn r ω).untopD 0) ω : ℝ))
      (systemMeasure lam μ₁ μ₂) ∧
    Integrable (fun ω ↦ (epochTime ((sedBusyEpochReturn r ω).untopD 0) ω : ℝ) ^ 2)
      (systemMeasure lam μ₁ μ₂) := by
  let P := systemMeasure lam μ₁ μ₂
  let τ_arr : SystemSample → WithTop ℕ := fun ω ↦ sedFirstArrivalEpoch ω + 1
  have hmp_arr := measurePreserving_stoppedShiftSample hlam hμ₁ hμ₂
    isStoppingTime_sedFirstArrivalEpoch_add_one
    (ae_sedFirstArrivalEpoch_add_one_ne_top hlam hμ₁ hμ₂)
  let T_arr : SystemSample → ℝ :=
    fun ω ↦ (epochTime ((sedFirstArrivalEpoch ω).untopD 0 + 1) ω : ℝ)
  let T0_q : SystemSample → ℝ :=
    fun ω ↦ (((sedEntranceTime r (sedFirstArrivalState r) {(0, 0)} ω).untopD 0 : ℝ≥0) : ℝ)
  let T_ret : SystemSample → ℝ :=
    fun ω ↦ T0_q (shiftSample ((τ_arr ω).untopD 0) ω)
  obtain ⟨harr1, harr2⟩ := integrable_firstArrivalTime_and_sq hlam hμ₁ hμ₂
  obtain ⟨-, hT01, hT02, -, -⟩ :=
    lem_E_B_bnd hlam hμ₁ hμ₂ hstab hr (sedFirstArrivalState r)
  have hret1 : Integrable T_ret P := hmp_arr.integrable_comp_of_integrable hT01
  have hret2 : Integrable (fun ω ↦ T_ret ω ^ 2) P := hmp_arr.integrable_comp_of_integrable hT02
  have hae_ret := hmp_arr.quasiMeasurePreserving.ae
    (ae_sedEpochEntrance_zero_ne_top hlam hμ₁ hμ₂ hstab hr (sedFirstArrivalState r))
  have hae_eq : (fun ω ↦ (epochTime ((sedBusyEpochReturn r ω).untopD 0) ω : ℝ)) =ᵐ[P]
      fun ω ↦ T_arr ω + T_ret ω := by
    filter_upwards [ae_epochDelta_pos_and_tendsto hlam hμ₁ hμ₂,
      ae_sedFirstArrivalEpoch_ne_top hlam hμ₁ hμ₂, hae_ret,
      ae_sedBusyEpochReturn_ne_top hlam hμ₁ hμ₂ hstab hr] with ω ⟨hpos, hω⟩ hfin hret _
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hτ_eq : (τ_arr ω).untopD 0 = k + 1 := by
      change (sedFirstArrivalEpoch ω + 1).untopD 0 = k + 1; rw [← hk]; rfl
    rw [hτ_eq] at hret
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hret
    have hbusy_eq : sedBusyEpochReturn r ω = WithTop.some (k + 1 + m) := by
      rw [sedBusyEpochReturn_def, ite_eq_right_iff.mpr fun h ↦ absurd h hfin, ← hk,
        WithTop.untopD_coe, ← hm]; rfl
    have hsh_pos : ∀ j, 0 < epochDelta j (shiftSample (k + 1) ω) := fun j ↦ by
      rw [epochDelta_shiftSample]; exact hpos (k + 1 + j)
    have hEnt := (sedEntranceTime_eq_epochTime_of_sedEpochEntrance_eq r
      (sedFirstArrivalState r) {(0, 0)} hsh_pos
      (tendsto_epochTime_shiftSample hω (k + 1)) hm.symm).1
    have hT_ret_eq : T_ret ω = (epochTime m (shiftSample (k + 1) ω) : ℝ) := by
      dsimp only [T_ret, T0_q]; rw [hτ_eq, hEnt, WithTop.untopD_coe]
    have hT_arr_eq : T_arr ω = (epochTime (k + 1) ω : ℝ) := by
      dsimp only [T_arr]; rw [← hk, WithTop.untopD_coe]
    rw [hbusy_eq, WithTop.untopD_coe, epochTime_add, NNReal.coe_add, hT_arr_eq, hT_ret_eq]
  have hsum2_int : Integrable (fun ω ↦ (T_arr ω + T_ret ω) ^ 2) P :=
    ((harr2.const_mul 2).add (hret2.const_mul 2)).mono'
      ((harr1.aestronglyMeasurable.add hret1.aestronglyMeasurable).pow 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
        nlinarith [sq_nonneg (T_arr ω - T_ret ω)])
  have hae_sq : (fun ω ↦ (epochTime ((sedBusyEpochReturn r ω).untopD 0) ω : ℝ) ^ 2) =ᵐ[P]
      fun ω ↦ (T_arr ω + T_ret ω) ^ 2 := hae_eq.mono fun _ hω ↦ congrArg (· ^ 2) hω
  exact ⟨(harr1.add hret1).congr hae_eq.symm, hsum2_int.congr hae_sq.symm⟩

end Papers.arxiv_2609_06881

end
