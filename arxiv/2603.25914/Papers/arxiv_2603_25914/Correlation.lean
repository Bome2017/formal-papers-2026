module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "An $Ω((\log n/\log\log
   n)^2)$ Cell-Probe Lower Bound for Dynamic Boolean Data Structures", arXiv:2603.25914,
   https://arxiv.org/abs/2603.25914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25914.CommLowerBound
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correlation Bound and Non-Asymptotic Communication Lower Bound (Section 3.2 of arXiv:2603.25914)

Formalizes the remaining core theorems of Section 3.2 (`main.tex` lines 1152–1288):

* `lemma_correlation` (`lem:correlation`):
  `I(S_Q; X | Z, E_Q = 1) ≤ (1 / (1 - α)²) · (|U| / m)`.
* `advantage_le_cond_add_compl`: sharp event-conditioning bound
  `𝔼_Z[|𝔼[f(S_Q, X) | Z]|] ≤ 𝔼_{Z | E_Q=1}[|𝔼[f(S_Q, X) | Z, E_Q=1]|] + Pr[E_Q = 0]`
  (sharper than the `+ 3 Pr[E_Q = 0]` bound in `main.tex` lines 1264–1276).
* `lemma_comm_lb_nonasymptotic` (`lem:comm_lb`, non-asymptotic form):
  any 2.5-round protocol with message bounds `bU, bPhi, bA` for `innerProductBool` satisfies
  `P.advantage ≤ 3 · 2^(-γ) + 2 α` whenever `2 γ ≤ (n - bPhi - 10 α - 1) - 2 B / α² - 1`
  and `bU / ((1 - α)² m) ≤ 2^(-2 γ)`.
-/

public section

namespace Papers.arxiv_2603_25914

open Cslib Cslib.BitString Cslib.Probability.PMF PaperLib.InformationTheory
open scoped BigOperators ENNReal

/-! ### Helper: Conditional independence lemmas for `fullJoint` -/

private lemma sum4_eq_zero_of_forall {α₁ α₂ α₃ α₄ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype α₄]
    {f : α₁ → α₂ → α₃ → α₄ → ℝ≥0∞} (h : ∀ a b c d, f a b c d = 0) :
    ∑ a : α₁, ∑ b : α₂, ∑ c : α₃, ∑ d : α₄, f a b c d = 0 :=
  Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => h a b c d

private lemma sum5_eq_zero_of_forall {α₁ α₂ α₃ α₄ α₅ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype α₄] [Fintype α₅]
    {f : α₁ → α₂ → α₃ → α₄ → α₅ → ℝ≥0∞} (h : ∀ a b c d e, f a b c d e = 0) :
    ∑ a : α₁, ∑ b : α₂, ∑ c : α₃, ∑ d : α₄, ∑ e : α₅, f a b c d e = 0 :=
  Finset.sum_eq_zero fun a _ => sum4_eq_zero_of_forall (h a)

/-- Under `fullJoint`, `X` is independent of `vecS`, so `I(vecS; X) = 0`. -/
private theorem fullJoint_mutualInfo_vecS_X {m n : ℕ} [NeZero m] (P : MultiphaseProtocol25 m n)
    (μS : PMF (BitString n)) :
    mutualInfo ((P.fullJoint μS).map fun o => (o.1, o.2.1)) = 0 := by
  classical
  set ν := P.fullJoint μS
  have hlaw : (ν.map fun o => (o.1, o.2.1)) =
      (pi fun _ : Fin m => μS).bind fun vecS =>
        (uniformOfFintype (BitString n)).map (vecS, ·) := by
    ext ⟨vecS, X⟩
    rw [PMF.map_apply, bind_map_prodMk_apply, tsum_fintype]
    simp only [Fintype.sum_prod_type]
    dsimp only [ν]
    simp_rw [fullJoint_apply]
    rw [Finset.sum_eq_single vecS]
    · rw [Finset.sum_eq_single X]
      · simp only [↓reduceIte, ← Finset.mul_sum]
        have hq := (uniformOfFintype (Fin m)).tsum_coe
        have hp := P.randPhiDist.tsum_coe
        have ha := P.randADist.tsum_coe
        have hb := P.randBDist.tsum_coe
        simp only [tsum_fintype] at hq hp ha hb
        simp only [hb, mul_one, ha, hp, hq]
      · intro X' _ hne
        exact sum4_eq_zero_of_forall fun _ _ _ _ => by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ X) h
    · intro vecS' _ hne
      exact sum5_eq_zero_of_forall fun _ _ _ _ _ => by simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ vecS) h
  rw [hlaw, mutualInfo_bind_map_prodMk]

/-- Under `fullJoint`, `Φ(U) = P.phi U rPhi` is conditionally independent of `vecS` given `(X, U)`:
`I(Φ(U); vecS | ((), (X, U))) = 0`. -/
private theorem fullJoint_cmi_phi_vecS {m n : ℕ} [NeZero m] (P : MultiphaseProtocol25 m n)
    (μS : PMF (BitString n)) :
    condMutualInfo ((P.fullJoint μS).map fun o =>
      (((), (o.2.1, P.varU o)), P.varPhi o, o.1)) = 0 := by
  classical
  set ν := P.fullJoint μS
  refine condMutualInfo_eq_zero_of_apply_eq_mul _
    (fun c phi => (P.randPhiDist.map fun rPhi => P.phi c.2.2 rPhi) phi)
    (fun c vecS =>
      if P.merlin vecS c.2.1 = c.2.2 then
        (pi fun _ : Fin m => μS) vecS * (uniformOfFintype (BitString n)) c.2.1
      else 0)
    fun ⟨⟨⟩, X, u⟩ phi vecS => ?_
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  simp only [Fintype.sum_prod_type]
  dsimp only [ν]
  simp_rw [P.varPhi_mk, P.varU_mk, fullJoint_apply]
  rw [Finset.sum_eq_single vecS]
  · rw [Finset.sum_eq_single X]
    · have hq := (uniformOfFintype (Fin m)).tsum_coe
      have ha := P.randADist.tsum_coe
      have hb := P.randBDist.tsum_coe
      simp only [tsum_fintype] at hq ha hb
      by_cases hu : P.merlin vecS X = u
      · simp only [hu, ↓reduceIte]
        have hstep : ∀ q : Fin m, ∀ rPhi : P.RandPhi, ∀ rA : P.RandA, ∀ rB : P.RandB,
            (if (((), X, u), phi, vecS) =
                (((), X, P.merlin vecS X), P.phi (P.merlin vecS X) rPhi, vecS)
              then (pi fun _ : Fin m => μS) vecS * (uniformOfFintype (BitString n) X *
                (uniformOfFintype (Fin m) q *
                  (P.randPhiDist rPhi * (P.randADist rA * P.randBDist rB))))
              else 0) =
            (uniformOfFintype (Fin m)) q * (P.randADist rA * (P.randBDist rB *
              ((if phi = P.phi u rPhi then P.randPhiDist rPhi else 0) *
                ((pi fun _ : Fin m => μS) vecS * (uniformOfFintype (BitString n)) X)))) := by
          intro q rPhi rA rB
          simp only [hu, Prod.mk.injEq, true_and, and_true]
          split_ifs <;> ring
        trans (∑ q : Fin m, ∑ rPhi : P.RandPhi, ∑ rA : P.RandA, ∑ rB : P.RandB,
            (uniformOfFintype (Fin m)) q * (P.randADist rA * (P.randBDist rB *
              ((if phi = P.phi u rPhi then P.randPhiDist rPhi else 0) *
                ((pi fun _ : Fin m => μS) vecS * (uniformOfFintype (BitString n)) X)))))
        · exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun rPhi _ =>
            Finset.sum_congr rfl fun rA _ => Finset.sum_congr rfl fun rB _ => by
              convert hstep q rPhi rA rB <;> exact hu.symm
        simp_rw [← Finset.mul_sum]
        simp_rw [← Finset.sum_mul, hb, ha, hq, one_mul]
        rw [← Finset.sum_mul]
      · simp only [hu, ↓reduceIte, mul_zero]
        exact sum4_eq_zero_of_forall fun _ _ _ _ => by simp [Ne.symm hu]
    · intro X' _ hne
      exact sum4_eq_zero_of_forall fun _ _ _ _ => by simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ X) h
  · intro vecS' _ hne
    exact sum5_eq_zero_of_forall fun _ _ _ _ _ => by simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ vecS) h

/-- Under `fullJoint`, `A_{Q_all} = P.alice vecS Φ(U) rA` is conditionally independent of `(X, U)`
given `(Φ(U), vecS)`: `I(A_{Q_all}; (X, U) | (Φ(U), vecS)) = 0`. -/
private theorem fullJoint_cmi_AAll_XU {m n : ℕ} [NeZero m] (P : MultiphaseProtocol25 m n)
    (μS : PMF (BitString n)) :
    condMutualInfo ((P.fullJoint μS).map fun o =>
      ((P.varPhi o, o.1), P.varAAll o, (o.2.1, P.varU o))) = 0 := by
  classical
  set ν := P.fullJoint μS
  refine condMutualInfo_eq_zero_of_apply_eq_mul _
    (fun c aAll => (P.randADist.map fun rA => P.alice c.2 c.1 rA) aAll)
    (fun c xu =>
      (pi fun _ : Fin m => μS) c.2 * ((uniformOfFintype (BitString n)) xu.1 *
        (if P.merlin c.2 xu.1 = xu.2 then
          (P.randPhiDist.map fun rPhi => P.phi xu.2 rPhi) c.1 else 0)))
    fun ⟨phi, vecS⟩ aAll ⟨X, u⟩ => ?_
  rw [PMF.map_apply, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, tsum_fintype]
  simp only [Fintype.sum_prod_type]
  dsimp only [ν]
  simp_rw [P.varPhi_mk, P.varAAll_mk, P.varU_mk, fullJoint_apply]
  rw [Finset.sum_eq_single vecS]
  · rw [Finset.sum_eq_single X]
    · have hq := (uniformOfFintype (Fin m)).tsum_coe
      have hb := P.randBDist.tsum_coe
      simp only [tsum_fintype] at hq hb
      by_cases hu : P.merlin vecS X = u
      · simp only [hu, ↓reduceIte]
        have hstep : ∀ q : Fin m, ∀ rPhi : P.RandPhi, ∀ rA : P.RandA, ∀ rB : P.RandB,
            (if ((phi, vecS), aAll, X, u) =
                ((P.phi (P.merlin vecS X) rPhi, vecS),
                  P.alice vecS (P.phi (P.merlin vecS X) rPhi) rA, X, P.merlin vecS X)
              then (pi fun _ : Fin m => μS) vecS * (uniformOfFintype (BitString n) X *
                (uniformOfFintype (Fin m) q *
                  (P.randPhiDist rPhi * (P.randADist rA * P.randBDist rB))))
              else 0) =
            (uniformOfFintype (Fin m)) q *
              ((if phi = P.phi u rPhi then P.randPhiDist rPhi else 0) *
                ((if aAll = P.alice vecS phi rA then P.randADist rA else 0) *
                  (P.randBDist rB *
                    ((pi fun _ : Fin m => μS) vecS * (uniformOfFintype (BitString n)) X)))) := by
          intro q rPhi rA rB
          simp only [hu, Prod.mk.injEq, and_true]
          by_cases hp : phi = P.phi u rPhi
          · subst hp
            by_cases ha : aAll = P.alice vecS (P.phi u rPhi) rA
            · simp only [ha, true_and, ↓reduceIte]; ring
            · simp [ha]
          · rw [ite_eq_right_iff.mpr fun hc => absurd hc hp,
              ite_eq_right_iff.mpr fun hc => absurd hc.1 hp, zero_mul, mul_zero]
        trans (∑ q : Fin m, ∑ rPhi : P.RandPhi, ∑ rA : P.RandA, ∑ rB : P.RandB,
            (uniformOfFintype (Fin m)) q *
              ((if phi = P.phi u rPhi then P.randPhiDist rPhi else 0) *
                ((if aAll = P.alice vecS phi rA then P.randADist rA else 0) *
                  (P.randBDist rB *
                    ((pi fun _ : Fin m => μS) vecS * (uniformOfFintype (BitString n)) X)))))
        · exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun rPhi _ =>
            Finset.sum_congr rfl fun rA _ => Finset.sum_congr rfl fun rB _ => by
              convert hstep q rPhi rA rB <;> exact hu.symm
        simp_rw [← Finset.mul_sum]
        simp_rw [← Finset.sum_mul, hb, hq, one_mul]
        simp only [mul_assoc, mul_left_comm, mul_comm]
        congr! 4
      · simp only [hu, ↓reduceIte, mul_zero]
        exact sum4_eq_zero_of_forall fun _ _ _ _ => by simp [Ne.symm hu]
    · intro X' _ hne
      exact sum4_eq_zero_of_forall fun _ _ _ _ => by simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ X) h
  · intro vecS' _ hne
    exact sum5_eq_zero_of_forall fun _ _ _ _ _ => by simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ vecS) h

/-- Under `fullJoint` filtered by any event `evQ` depending only on `(vecS, X, Q, rPhi, rA)`,
Bob's output `B_Q` is conditionally independent of `S_Q` given `(W, X, U)`:
`I(B_Q; S_Q | (W, X, U), evQ) = 0`. -/
private theorem fullJoint_filter_cmi_BQ_SQ {m n : ℕ} [NeZero m] (P : MultiphaseProtocol25 m n)
    (μS : PMF (BitString n)) (evQ : Set (P.FullOutcome m n))
    (hEQ : ∃ o ∈ evQ, o ∈ (P.fullJoint μS).support)
    (hevQ_ind : ∀ o₁ o₂ : P.FullOutcome m n,
      o₁.1 = o₂.1 → o₁.2.1 = o₂.2.1 → o₁.2.2.1 = o₂.2.2.1 →
      o₁.2.2.2.1 = o₂.2.2.2.1 → o₁.2.2.2.2.1 = o₂.2.2.2.2.1 → (o₁ ∈ evQ ↔ o₂ ∈ evQ)) :
    condMutualInfo (((P.fullJoint μS).filter evQ hEQ).map fun o =>
      ((P.varW o, (o.2.1, P.varU o)), P.varBQ o, P.varSQ o)) = 0 := by
  classical
  set ν := P.fullJoint μS
  set μQ := ν.filter evQ hEQ
  let bOf : P.VarWType m n × BitString n × P.MsgU → P.RandB → Bool :=
    fun c rB => P.bob c.2.1 c.2.2 c.1.1 c.1.2.2.2 (c.1.2.1 c.1.2.2.2) rB
  -- Exact product factorization `μQ.map ((W, X, U), B_Q, S_Q)` at `(c, b, s)`:
  refine condMutualInfo_eq_zero_of_apply_eq_mul _
    (fun c b => (P.randBDist.map (bOf c)) b)
    (fun c s => (μQ.map fun o => ((P.varW o, (o.2.1, P.varU o)), P.varSQ o)) (c, s))
    fun c b s => ?_
  rw [PMF.map_apply, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, tsum_fintype]
  simp only [Fintype.sum_prod_type, P.varSQ_mk]
  -- Pull `rB` out of the `μQ` sum using `hevQ_ind` and `fullJoint_apply`!
  have hpull : ∀ (vecS : Fin m → BitString n) (X : BitString n) (q : Fin m)
      (rPhi : P.RandPhi) (rA : P.RandA),
      ∑ rB : P.RandB,
          (if (c, b, s) = ((P.varW (vecS, X, q, rPhi, rA, rB),
              (X, P.varU (vecS, X, q, rPhi, rA, rB))),
              P.varBQ (vecS, X, q, rPhi, rA, rB), vecS q)
            then μQ (vecS, X, q, rPhi, rA, rB) else 0) =
        (∑ rB : P.RandB, if b = bOf c rB then P.randBDist rB else 0) *
          (∑ rB : P.RandB,
            if (c, s) = ((P.varW (vecS, X, q, rPhi, rA, rB),
                (X, P.varU (vecS, X, q, rPhi, rA, rB))), vecS q)
              then μQ (vecS, X, q, rPhi, rA, rB) else 0) := by
    intro vecS X q rPhi rA
    -- Pick a canonical `rB₀` to test `(vecS, X, q, rPhi, rA, rB) ∈ evQ`:
    obtain ⟨rB₀⟩ := P.randBDist.support_nonempty
    have hev_const : ∀ rB : P.RandB,
        ((vecS, X, q, rPhi, rA, rB) ∈ evQ) ↔ ((vecS, X, q, rPhi, rA, rB₀) ∈ evQ) :=
      fun rB => hevQ_ind _ _ rfl rfl rfl rfl rfl
    have hμQ_factor : ∀ rB : P.RandB,
        μQ (vecS, X, q, rPhi, rA, rB) =
          P.randBDist rB *
            ((if (vecS, X, q, rPhi, rA, rB₀) ∈ evQ then
              (pi fun _ : Fin m => μS) vecS * ((uniformOfFintype (BitString n)) X *
                ((uniformOfFintype (Fin m)) q * (P.randPhiDist rPhi * P.randADist rA))) else 0) /
              ν.toOuterMeasure evQ) := by
      intro rB
      dsimp only [μQ]
      rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, ← div_eq_mul_inv]
      by_cases h0 : (vecS, X, q, rPhi, rA, rB₀) ∈ evQ
      · rw [Set.indicator_of_mem ((hev_const rB).mpr h0),
          ite_eq_left_iff.mpr (fun hc => absurd h0 hc)]
        dsimp only [ν]
        rw [fullJoint_apply, div_eq_mul_inv, div_eq_mul_inv]
        ring
      · rw [Set.indicator_of_notMem (fun hm => h0 ((hev_const rB).mp hm)),
          ite_eq_right_iff.mpr (fun hc => absurd hc h0), ENNReal.zero_div, mul_zero]
    have hW_const : ∀ rB : P.RandB,
        (P.varW (vecS, X, q, rPhi, rA, rB), (X, P.varU (vecS, X, q, rPhi, rA, rB))) =
          (P.varW (vecS, X, q, rPhi, rA, rB₀), (X, P.varU (vecS, X, q, rPhi, rA, rB₀))) :=
      fun _ => rfl
    have hBQ_eq : ∀ rB : P.RandB,
        P.varBQ (vecS, X, q, rPhi, rA, rB) =
          bOf (P.varW (vecS, X, q, rPhi, rA, rB₀), (X, P.varU (vecS, X, q, rPhi, rA, rB₀))) rB :=
      fun _ => rfl
    have hrb_sum : ∑ rB : P.RandB, P.randBDist rB = 1 := by
      have := P.randBDist.tsum_coe; rwa [tsum_fintype] at this
    by_cases hcs : (c, s) =
        ((P.varW (vecS, X, q, rPhi, rA, rB₀), (X, P.varU (vecS, X, q, rPhi, rA, rB₀))), vecS q)
    · obtain ⟨hc, hs⟩ := Prod.mk.inj hcs
      have h1 : ∀ rB : P.RandB,
          (if (c, b, s) = ((P.varW (vecS, X, q, rPhi, rA, rB),
              (X, P.varU (vecS, X, q, rPhi, rA, rB))),
              P.varBQ (vecS, X, q, rPhi, rA, rB), vecS q)
            then μQ (vecS, X, q, rPhi, rA, rB) else 0) =
          (if b = bOf c rB then P.randBDist rB else 0) *
            ((if (vecS, X, q, rPhi, rA, rB₀) ∈ evQ then
              (pi fun _ : Fin m => μS) vecS * ((uniformOfFintype (BitString n)) X *
                ((uniformOfFintype (Fin m)) q * (P.randPhiDist rPhi * P.randADist rA))) else 0) /
              ν.toOuterMeasure evQ) := by
        intro rB
        rw [hW_const rB, hBQ_eq rB, hμQ_factor rB, ← hc]
        simp only [Prod.mk.injEq, true_and, hs, and_true]
        split_ifs <;> ring
      have h2 : ∀ rB : P.RandB,
          (if (c, s) = ((P.varW (vecS, X, q, rPhi, rA, rB),
              (X, P.varU (vecS, X, q, rPhi, rA, rB))), vecS q)
            then μQ (vecS, X, q, rPhi, rA, rB) else 0) =
          P.randBDist rB *
            ((if (vecS, X, q, rPhi, rA, rB₀) ∈ evQ then
              (pi fun _ : Fin m => μS) vecS * ((uniformOfFintype (BitString n)) X *
                ((uniformOfFintype (Fin m)) q * (P.randPhiDist rPhi * P.randADist rA))) else 0) /
              ν.toOuterMeasure evQ) := by
        intro rB
        rw [hW_const rB, hμQ_factor rB, ← hc, ← hs]
        simp
      simp_rw [h1, h2, ← Finset.sum_mul, hrb_sum, one_mul]
    · have h1 : ∀ rB : P.RandB,
          (if (c, b, s) = ((P.varW (vecS, X, q, rPhi, rA, rB),
              (X, P.varU (vecS, X, q, rPhi, rA, rB))),
              P.varBQ (vecS, X, q, rPhi, rA, rB), vecS q)
            then μQ (vecS, X, q, rPhi, rA, rB) else 0) = 0 := fun rB => by
        rw [hW_const rB]
        have hne : (c, b, s) ≠ ((P.varW (vecS, X, q, rPhi, rA, rB₀),
            (X, P.varU (vecS, X, q, rPhi, rA, rB₀))),
            P.varBQ (vecS, X, q, rPhi, rA, rB), vecS q) := fun h => by
          apply hcs; exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2
        simp [hne]
      have h2 : ∀ rB : P.RandB,
          (if (c, s) = ((P.varW (vecS, X, q, rPhi, rA, rB),
              (X, P.varU (vecS, X, q, rPhi, rA, rB))), vecS q)
            then μQ (vecS, X, q, rPhi, rA, rB) else 0) = 0 := fun rB => by
        rw [hW_const rB]; simp [hcs]
      simp_rw [h1, h2]
      simp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun vecS _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun rPhi _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun rA _ => ?_
  convert hpull vecS X q rPhi rA <;> (split_ifs <;> simp_all)

/-! ### Lemma 3.8 (`lem:correlation`): Small Correlation Between `S_Q` and `X` -/

/-- **Lemma 3.8 (`lem:correlation`)**:
For any deterministic events `E1(W)` and `E2(W, S_Q)` with `Pr[E_Q] ≥ (1 - α)^2` (`α < 1`),
and `|U| ≤ bU`, we have `I(S_Q; X | Z, E_Q = 1) ≤ bU / ((1 - α)^2 * m)`. -/
theorem lemma_correlation {m n : ℕ} [NeZero m] (P : MultiphaseProtocol25 m n)
    (μS : PMF (BitString n)) {bU α : ℝ} (hU : P.HasMsgUBound bU) (hα1 : α < 1)
    (E1 : P.VarWType m n → Bool) (E2 : P.VarWType m n × BitString n → Bool)
    (hEQ : ∃ o ∈ {o | E1 (P.varW o) = true ∧ E2 (P.varW o, P.varSQ o) = true},
      o ∈ (P.fullJoint μS).support)
    (hprob : (1 - α) ^ 2 ≤
      ((P.fullJoint μS).toOuterMeasure
        {o | E1 (P.varW o) = true ∧ E2 (P.varW o, P.varSQ o) = true}).toReal) :
    condMutualInfo (((P.fullJoint μS).filter
        {o | E1 (P.varW o) = true ∧ E2 (P.varW o, P.varSQ o) = true} hEQ).map
        fun o => (P.varZ o, P.varSQ o, P.varX o)) ≤
      bU / ((1 - α) ^ 2 * (m : ℝ)) := by
  classical
  set ν := P.fullJoint μS
  set ev1 : Set (P.FullOutcome m n) := {o | E1 (P.varW o) = true}
  set evQ : Set (P.FullOutcome m n) :=
    {o | E1 (P.varW o) = true ∧ E2 (P.varW o, P.varSQ o) = true}
  set μQ := ν.filter evQ hEQ
  -- Step A: `I(S_Q; X | Z, E_Q=1) ≤ I(S_Q; (X, U) | Z, E_Q=1)`.
  have hA : condMutualInfo (μQ.map fun o => (P.varZ o, P.varSQ o, P.varX o)) ≤
      condMutualInfo (μQ.map fun o => (P.varZ o, P.varSQ o, (P.varX o, P.varU o))) :=
    condMutualInfo_map_le_of_comp μQ P.varZ P.varSQ P.varSQ
      (fun o => (P.varX o, P.varU o)) P.varX id (fun _ _ => rfl) Prod.fst (fun _ _ => rfl)
  -- Step B: `I(S_Q; (X, U) | (W, B_Q), E_Q=1) ≤ I(S_Q; (X, U) | W, E_Q=1)`.
  have hB : condMutualInfo (μQ.map fun o => (P.varZ o, P.varSQ o, (P.varX o, P.varU o))) ≤
      condMutualInfo (μQ.map fun o => (P.varW o, P.varSQ o, (P.varX o, P.varU o))) :=
    condMutualInfo_map_pair_snd_le_of_eq_zero μQ P.varW P.varBQ P.varSQ
      (fun o => (P.varX o, P.varU o))
      (fullJoint_filter_cmi_BQ_SQ P μS evQ hEQ fun _ _ h1 h2 h3 h4 h5 => by
        simp only [evQ, Set.mem_ofPred_eq, P.varW_congr h1 h2 h3 h4 h5, P.varSQ_congr h1 h3])
  -- Step C: Uncondition `E_Q` via `condMutualInfo_filter_le` (for `E2` then `E1`):
  have hE1 : ∃ o ∈ ev1, o ∈ ν.support := by
    obtain ⟨o, ho, hsupp⟩ := hEQ
    exact ⟨o, ho.1, hsupp⟩
  set μ1 := ν.filter ev1 hE1
  have hE2_μ1 : ∃ o ∈ {o | E2 (P.varW o, P.varSQ o) = true}, o ∈ μ1.support := by
    obtain ⟨o, ho, hsupp⟩ := hEQ
    exact ⟨o, ho.2, (PMF.mem_support_filter_iff hE1).mpr ⟨ho.1, hsupp⟩⟩
  have hp1_ne0 : ν.toOuterMeasure ev1 ≠ 0 :=
    (ENNReal.toReal_pos_iff.mp ((toOuterMeasure_toReal_pos_iff ν ev1).mpr hE1)).1.ne'
  have hp1_ne_top : ν.toOuterMeasure ev1 ≠ ⊤ := toOuterMeasure_ne_top ν ev1
  have hmul_eq : ν.toOuterMeasure ev1 * μ1.toOuterMeasure {o | E2 (P.varW o, P.varSQ o) = true} =
      ν.toOuterMeasure evQ := by
    rw [PMF.toOuterMeasure_apply μ1, PMF.toOuterMeasure_apply ν evQ, tsum_fintype, tsum_fintype,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun o' _ => ?_
    by_cases h1 : o' ∈ ev1 <;> by_cases h2 : E2 (P.varW o', P.varSQ o') = true
    · have hmQ : o' ∈ evQ := ⟨h1, h2⟩
      rw [Set.indicator_of_mem h2, Set.indicator_of_mem hmQ]
      dsimp only [μ1]
      rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, ← div_eq_mul_inv,
        Set.indicator_of_mem h1]
      exact ENNReal.mul_div_cancel hp1_ne0 hp1_ne_top
    · have hmQ : o' ∉ evQ := fun hm => h2 hm.2
      rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem hmQ, mul_zero]
    · have hmQ : o' ∉ evQ := fun hm => h1 hm.1
      rw [Set.indicator_of_mem h2, Set.indicator_of_notMem hmQ]
      dsimp only [μ1]
      rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, Set.indicator_of_notMem h1, zero_mul,
        mul_zero]
    · have hmQ : o' ∉ evQ := fun hm => h1 hm.1
      rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem hmQ, mul_zero]
  have hμQ_eq : μQ = μ1.filter {o | E2 (P.varW o, P.varSQ o) = true} hE2_μ1 := by
    ext o
    dsimp only [μQ]
    rw [PMF.filter_apply, PMF.filter_apply, ← PMF.toOuterMeasure_apply,
      ← PMF.toOuterMeasure_apply, ← hmul_eq]
    by_cases h1 : o ∈ ev1 <;> by_cases h2 : E2 (P.varW o, P.varSQ o) = true
    · have hmQ : o ∈ evQ := ⟨h1, h2⟩
      rw [Set.indicator_of_mem hmQ, Set.indicator_of_mem h2]
      dsimp only [μ1]
      rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, Set.indicator_of_mem h1,
        ENNReal.mul_inv (Or.inl hp1_ne0) (Or.inl hp1_ne_top), mul_assoc,
        mul_comm (ν.toOuterMeasure ev1)⁻¹]
    · have hmQ : o ∉ evQ := fun hm => h2 hm.2
      rw [Set.indicator_of_notMem hmQ, Set.indicator_of_notMem h2, zero_mul, zero_mul]
    · have hmQ : o ∉ evQ := fun hm => h1 hm.1
      rw [Set.indicator_of_notMem hmQ, Set.indicator_of_mem h2]
      dsimp only [μ1]
      rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, Set.indicator_of_notMem h1,
        zero_mul, zero_mul, zero_mul]
    · have hmQ : o ∉ evQ := fun hm => h1 hm.1
      rw [Set.indicator_of_notMem hmQ, Set.indicator_of_notMem h2, zero_mul, zero_mul]
  have hprob_split : (ν.toOuterMeasure evQ).toReal =
      (ν.toOuterMeasure ev1).toReal *
        (μ1.toOuterMeasure {o | E2 (P.varW o, P.varSQ o) = true}).toReal := by
    rw [← ENNReal.toReal_mul, hmul_eq]
  have hstepC2 : (μ1.toOuterMeasure {o | E2 (P.varW o, P.varSQ o) = true}).toReal *
      condMutualInfo (μQ.map fun o => (P.varW o, P.varSQ o, (P.varX o, P.varU o))) ≤
      condMutualInfo (μ1.map fun o => (P.varW o, P.varSQ o, (P.varX o, P.varU o))) := by
    rw [hμQ_eq]
    have h1 := condMutualInfo_filter_le μ1 (fun o => E2 (P.varW o, P.varSQ o)) hE2_μ1
      P.varW P.varSQ (fun o => (P.varX o, P.varU o))
    have h2 : condMutualInfo (μ1.map fun o =>
          ((P.varW o, E2 (P.varW o, P.varSQ o)), P.varSQ o, (P.varX o, P.varU o))) ≤
        condMutualInfo (μ1.map fun o => (P.varW o, P.varSQ o, (P.varX o, P.varU o))) :=
      condMutualInfo_map_pair_fst_le_of_eq_zero μ1 P.varW (fun o => E2 (P.varW o, P.varSQ o))
        P.varSQ (fun o => (P.varX o, P.varU o))
        (by
          rw [condMutualInfo_map_swap]
          exact condMutualInfo_map_eq_zero_of_determined μ1
            (fun o => (P.varW o, P.varSQ o)) (fun o => (P.varX o, P.varU o))
            (fun o => E2 (P.varW o, P.varSQ o)) E2 (fun _ _ => rfl))
    exact h1.trans h2
  have hstepC1 : (ν.toOuterMeasure ev1).toReal *
      condMutualInfo (μ1.map fun o => (P.varW o, P.varSQ o, (P.varX o, P.varU o))) ≤
      condMutualInfo (ν.map fun o => (P.varW o, P.varSQ o, (P.varX o, P.varU o))) := by
    have h1 := condMutualInfo_filter_le ν (fun o => E1 (P.varW o)) hE1
      P.varW P.varSQ (fun o => (P.varX o, P.varU o))
    have h2 : condMutualInfo (ν.map fun o =>
          ((P.varW o, E1 (P.varW o)), P.varSQ o, (P.varX o, P.varU o))) =
        condMutualInfo (ν.map fun o => (P.varW o, P.varSQ o, (P.varX o, P.varU o))) :=
      condMutualInfo_map_congr_cond ν P.varSQ (fun o => (P.varX o, P.varU o))
        (e := fun w => (w, E1 w)) (fun _ _ h => congrArg Prod.fst h) (fun _ _ => rfl)
    exact h2 ▸ h1
  have hC : (1 - α) ^ 2 *
      condMutualInfo (μQ.map fun o => (P.varW o, P.varSQ o, (P.varX o, P.varU o))) ≤
      condMutualInfo (ν.map fun o => (P.varW o, P.varSQ o, (P.varX o, P.varU o))) := by
    have h1 : (ν.toOuterMeasure evQ).toReal *
        condMutualInfo (μQ.map fun o => (P.varW o, P.varSQ o, (P.varX o, P.varU o))) ≤
        condMutualInfo (ν.map fun o => (P.varW o, P.varSQ o, (P.varX o, P.varU o))) := by
      rw [hprob_split, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hstepC2 ENNReal.toReal_nonneg).trans hstepC1
    have h2 := mul_le_mul_of_nonneg_right hprob (condMutualInfo_nonneg
      (μQ.map fun o => (P.varW o, P.varSQ o, (P.varX o, P.varU o))))
    exact h2.trans h1
  -- Step D: Direct sum `I(S_Q; (X, U) | W) = I(vecS; (X, U) | Φ(U), A_{Q_all}) / m`.
  have hD : condMutualInfo (ν.map fun o => (P.varW o, P.varSQ o, (P.varX o, P.varU o))) =
      condMutualInfo (ν.map fun o =>
        ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o))) / (m : ℝ) := by
    have hre : condMutualInfo (ν.map fun o => (P.varW o, P.varSQ o, (P.varX o, P.varU o))) =
        condMutualInfo (ν.map fun o =>
          (((P.varPhi o, P.varAAll o), MultiphaseProtocol25.prefixVecS o.1 o.2.2.1, o.2.2.1),
            P.varSQ o, (P.varX o, P.varU o))) :=
      (condMutualInfo_map_congr_cond ν P.varSQ (fun o => (P.varX o, P.varU o))
        (e := fun w : P.VarWType m n => ((w.1, w.2.1), w.2.2.1, w.2.2.2))
        (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl) (fun _ _ => rfl)).symm
    rw [hre]
    refine direct_sum_condMutualInfo_cond ν (fun o => (P.varPhi o, P.varAAll o))
      Prod.fst (fun o => o.2.2.1) (fun o => (P.varX o, P.varU o)) fun k hk => ?_
    -- Show `Q` is uniform and independent of `(vecS, (X, U))` under `conditionalSnd` at `k`:
    have hQfull := fullJoint_Q_indep P μS
      (fun o => ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o)))
      (fun o₁ o₂ h1 h2 h3 => by
        have hrPhi : o₁.2.2.2.1 = o₂.2.2.2.1 := congrArg Prod.fst h3
        have hrA : o₁.2.2.2.2.1 = o₂.2.2.2.2.1 := congrArg (fun x => x.2.1) h3
        exact Prod.ext (Prod.ext (P.varPhi_congr h1 h2 hrPhi) (P.varAAll_congr h1 h2 hrPhi hrA))
          (Prod.ext h1 (Prod.ext (P.varX_congr h2) (P.varU_congr h1 h2))))
    set νk := conditionalSnd (ν.map fun o => ((P.varPhi o, P.varAAll o), o)) k
    ext ⟨q, sxu⟩
    rw [PMF.map_apply, bind_map_prodMk_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    have hrew : ∀ o : P.FullOutcome m n,
        (if (q, sxu) = (o.2.2.1, (o.1, P.varX o, P.varU o)) then νk o else 0) =
          (if (o.2.2.1, ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o))) = (q, (k, sxu))
            then ν o else 0) / (ν.map fun o => (P.varPhi o, P.varAAll o)) k := by
      intro o
      rw [conditionalSnd_map_prodMk_apply ν (fun o => (P.varPhi o, P.varAAll o)) hk]
      by_cases h1 : (P.varPhi o, P.varAAll o) = k <;> by_cases h2 : (q, sxu) =
          (o.2.2.1, (o.1, P.varX o, P.varU o))
      · obtain ⟨h2a, h2b⟩ := Prod.mk.inj h2
        have hEq : (o.2.2.1, ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o))) =
            (q, (k, sxu)) :=
          Prod.ext h2a.symm (Prod.ext h1 h2b.symm)
        rw [ite_eq_left_iff.mpr (fun hc => absurd h2 hc),
          ite_eq_left_iff.mpr (fun hc => absurd h1 hc),
          ite_eq_left_iff.mpr (fun hc => absurd hEq hc)]
      · have hne : (o.2.2.1, ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o))) ≠
            (q, (k, sxu)) := fun h => h2 (Prod.ext (Prod.mk.inj h).1.symm
              (Prod.mk.inj (Prod.mk.inj h).2).2.symm)
        simp [h2, hne]
      · have hne : (o.2.2.1, ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o))) ≠
            (q, (k, sxu)) := fun h => h1 (Prod.mk.inj (Prod.mk.inj h).2).1
        simp [h1, hne]
      · have hne : (o.2.2.1, ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o))) ≠
            (q, (k, sxu)) := fun h => h1 (Prod.mk.inj (Prod.mk.inj h).2).1
        simp [h1, hne]
    have hrew2 : ∀ o : P.FullOutcome m n,
        (if sxu = (o.1, P.varX o, P.varU o) then νk o else 0) =
          (if ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o)) = (k, sxu)
            then ν o else 0) / (ν.map fun o => (P.varPhi o, P.varAAll o)) k := by
      intro o
      rw [conditionalSnd_map_prodMk_apply ν (fun o => (P.varPhi o, P.varAAll o)) hk]
      by_cases h1 : (P.varPhi o, P.varAAll o) = k <;> by_cases h2 : sxu = (o.1, P.varX o, P.varU o)
      · have hEq : ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o)) = (k, sxu) :=
          Prod.ext h1 h2.symm
        rw [ite_eq_left_iff.mpr (fun hc => absurd h2 hc),
          ite_eq_left_iff.mpr (fun hc => absurd h1 hc),
          ite_eq_left_iff.mpr (fun hc => absurd hEq hc)]
      · have hne : ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o)) ≠ (k, sxu) :=
          fun h => h2 (Prod.mk.inj h).2.symm
        simp [h2, hne]
      · have hne : ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o)) ≠ (k, sxu) :=
          fun h => h1 (Prod.mk.inj h).1
        simp [h1, hne]
      · have hne : ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o)) ≠ (k, sxu) :=
          fun h => h1 (Prod.mk.inj h).1
        simp [h1, hne]
    trans (∑ o : P.FullOutcome m n,
        (if (o.2.2.1, ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o))) = (q, (k, sxu))
          then ν o else 0) / (ν.map fun o => (P.varPhi o, P.varAAll o)) k)
    · exact Finset.sum_congr rfl fun o _ => by convert hrew o
    symm
    trans ((uniformOfFintype (Fin m)) q * ∑ o : P.FullOutcome m n,
        (if ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o)) = (k, sxu)
          then ν o else 0) / (ν.map fun o => (P.varPhi o, P.varAAll o)) k)
    · exact congrArg ((uniformOfFintype (Fin m)) q * ·)
        (Finset.sum_congr rfl fun o _ => by convert hrew2 o)
    symm
    rw [← ENNReal.sum_div, ← ENNReal.sum_div, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
    congr 1
    have hleft : ∑ o : P.FullOutcome m n,
        (if (o.2.2.1, ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o))) = (q, (k, sxu))
          then ν o else 0) =
        (ν.map fun o => (o.2.2.1, ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o))))
          (q, (k, sxu)) := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun o _ => by simp [eq_comm]
    have hright : ∑ o : P.FullOutcome m n,
        (if ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o)) = (k, sxu)
          then ν o else 0) =
        (ν.map fun o => ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o))) (k, sxu) := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun o _ => by simp [eq_comm]
    rw [hleft, hright, hQfull, bind_map_prodMk_apply]
  -- Step E: Drop `A_{Q_all}` then `Φ(U)` via `fact_chain_rule_two`:
  have hE1_drop : condMutualInfo (ν.map fun o =>
        ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o))) ≤
      condMutualInfo (ν.map fun o => (P.varPhi o, o.1, (P.varX o, P.varU o))) :=
    condMutualInfo_map_pair_fst_le_of_eq_zero ν P.varPhi P.varAAll Prod.fst
      (fun o => (P.varX o, P.varU o)) (fullJoint_cmi_AAll_XU P μS)
  have hE2_drop : condMutualInfo (ν.map fun o => (P.varPhi o, o.1, (P.varX o, P.varU o))) ≤
      mutualInfo (ν.map fun o => (o.1, (P.varX o, P.varU o))) := by
    have hunit : condMutualInfo (ν.map fun o => (P.varPhi o, o.1, (P.varX o, P.varU o))) =
        condMutualInfo (ν.map fun o => (((), P.varPhi o), o.1, (P.varX o, P.varU o))) :=
      (condMutualInfo_map_congr_cond ν Prod.fst (fun o => (P.varX o, P.varU o))
        (e := fun p => ((), p)) (fun _ _ h => congrArg Prod.snd h) (fun _ _ => rfl)).symm
    have hdrop := condMutualInfo_map_pair_snd_le_of_eq_zero ν (fun _ => ()) P.varPhi Prod.fst
      (fun o => (P.varX o, P.varU o)) (fullJoint_cmi_phi_vecS P μS)
    have hmi : condMutualInfo (ν.map fun o => ((), o.1, (P.varX o, P.varU o))) =
        mutualInfo (ν.map fun o => (o.1, (P.varX o, P.varU o))) := by
      rw [condMutualInfo_map, mutualInfo_map]
      have h0 : entropy (ν.map fun _ : P.FullOutcome m n => ()) = 0 := by
        rw [PMF.map_const ν (), entropy_pure]
      have h1 := entropy_map_eq_of_comp ν (F := Prod.fst) (G := fun o => ((), o.1))
        (e := fun x => ((), x)) (fun _ _ h => congrArg Prod.snd h) (fun _ _ => rfl)
      have h2 := entropy_map_eq_of_comp ν (F := fun o => (P.varX o, P.varU o))
        (G := fun o => ((), (P.varX o, P.varU o))) (e := fun x => ((), x))
        (fun _ _ h => congrArg Prod.snd h) (fun _ _ => rfl)
      have h3 := entropy_map_eq_of_comp ν (F := fun o => (o.1, (P.varX o, P.varU o)))
        (G := fun o => ((), o.1, (P.varX o, P.varU o))) (e := fun x => ((), x))
        (fun _ _ h => congrArg Prod.snd h) (fun _ _ => rfl)
      linarith
    linarith
  -- Step F: `I(vecS; (X, U)) = I(vecS; X) + I(vecS; U | X) ≤ 0 + H(U) ≤ bU`.
  have hF : mutualInfo (ν.map fun o => (o.1, (P.varX o, P.varU o))) ≤ bU := by
    have hchain := mutualInfo_map_prodMk_eq_add ν P.varX P.varU Prod.fst
    rw [← mutualInfo_map_swap (ν.map fun o => (o.1, (P.varX o, P.varU o))), PMF.map_comp,
      show Prod.swap ∘ (fun o : P.FullOutcome m n => (o.1, (P.varX o, P.varU o))) =
        fun o => ((P.varX o, P.varU o), o.1) from rfl, hchain]
    have hSX : mutualInfo (ν.map fun o => (P.varX o, o.1)) = 0 := by
      have h := mutualInfo_map_swap (ν.map fun o => (o.1, o.2.1))
      rw [PMF.map_comp] at h
      exact h.trans (fullJoint_mutualInfo_vecS_X P μS)
    have hSU : condMutualInfo (ν.map fun o => (P.varX o, P.varU o, o.1)) ≤ bU := by
      have h1 := condMutualInfo_le_conditionalEntropy_fst
        (ν.map fun o => (P.varX o, P.varU o, o.1))
      have h2 := conditionalEntropy_le_entropy_map_snd
        ((ν.map fun o => (P.varX o, P.varU o, o.1)).map (Prod.map id Prod.fst))
      have h3 : entropy (((ν.map fun o => (P.varX o, P.varU o, o.1)).map
          (Prod.map id Prod.fst)).map Prod.snd) ≤ Real.logb 2 (Fintype.card P.MsgU) :=
        entropy_le_log_card _
      exact h1.trans (h2.trans (h3.trans hU))
    linarith
  -- Combine Steps A–F:
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have h1mα_pos : (0 : ℝ) < (1 - α) ^ 2 := sq_pos_of_pos (by linarith)
  have htop : (1 - α) ^ 2 *
      condMutualInfo (μQ.map fun o => (P.varZ o, P.varSQ o, P.varX o)) ≤ bU / (m : ℝ) :=
    calc (1 - α) ^ 2 * condMutualInfo (μQ.map fun o => (P.varZ o, P.varSQ o, P.varX o))
        ≤ (1 - α) ^ 2 *
            condMutualInfo (μQ.map fun o => (P.varW o, P.varSQ o, (P.varX o, P.varU o))) :=
          mul_le_mul_of_nonneg_left (hA.trans hB) h1mα_pos.le
      _ ≤ condMutualInfo (ν.map fun o => (P.varW o, P.varSQ o, (P.varX o, P.varU o))) := hC
      _ = condMutualInfo (ν.map fun o =>
            ((P.varPhi o, P.varAAll o), o.1, (P.varX o, P.varU o))) / (m : ℝ) := hD
      _ ≤ bU / (m : ℝ) :=
          div_le_div_of_nonneg_right (hE1_drop.trans (hE2_drop.trans hF)) hm_pos.le
  rw [show bU / ((1 - α) ^ 2 * (m : ℝ)) = (bU / (m : ℝ)) / (1 - α) ^ 2 by field_simp]
  exact (le_div_iff₀ h1mα_pos).mpr (by linarith)

/-! ### Sharp Event-Conditioning Bound and Non-Asymptotic Communication Lower Bound -/

/-- Sharp event-conditioning bound for expected absolute correlation (refining `main.tex`
lines 1264–1276 from `+ 3 Pr[E_Q = 0]` to `+ Pr[E_Q = 0]`):
for any event `ev` with `Pr[ev] > 0`,
`𝔼_Z[|𝔼[f(S_Q, X) | Z]|] ≤ 𝔼_{Z | ev}[|𝔼[f(S_Q, X) | Z, ev]|] + (1 - Pr[ev])`. -/
theorem advantage_le_cond_add_compl {Ω ζ α β : Type*} [Finite Ω] [Fintype ζ] [Fintype α] [Fintype β]
    (ν : PMF Ω) (Z : Ω → ζ) (Y : Ω → α) (X : Ω → β) (f : α → β → Bool)
    (ev : Set Ω) (hev : ∃ ω ∈ ev, ω ∈ ν.support) :
    ∑ z : ζ, ((ν.map Z) z).toReal *
        |∑ yx : α × β,
          (conditionalSnd (ν.map fun ω => (Z ω, (Y ω, X ω))) z yx).toReal *
            signVal (f yx.1 yx.2)| ≤
      ∑ z : ζ, (((ν.filter ev hev).map Z) z).toReal *
        |∑ yx : α × β,
          (conditionalSnd ((ν.filter ev hev).map fun ω => (Z ω, (Y ω, X ω))) z yx).toReal *
            signVal (f yx.1 yx.2)| +
      (1 - (ν.toOuterMeasure ev).toReal) := by
  classical
  let _ := Fintype.ofFinite Ω
  set J := ν.map fun ω => (Z ω, (Y ω, X ω))
  set μE := ν.filter ev hev
  set JE := μE.map fun ω => (Z ω, (Y ω, X ω))
  have hJfst : J.map Prod.fst = ν.map Z := by rw [PMF.map_comp]; rfl
  have hJEfst : JE.map Prod.fst = μE.map Z := by rw [PMF.map_comp]; rfl
  -- Decompose `J(z, yx) = Pr[ev] * JE(z, yx) + J_compl(z, yx)`:
  have hdecomp : ∀ z : ζ, ∀ yx : α × β,
      (J (z, yx)).toReal = (ν.toOuterMeasure ev).toReal * (JE (z, yx)).toReal +
        ∑ ω : Ω, if ω ∉ ev ∧ (z, yx) = (Z ω, (Y ω, X ω)) then (ν ω).toReal else 0 := by
    intro z yx
    have hpE_ne0 : ν.toOuterMeasure ev ≠ 0 :=
      (ENNReal.toReal_pos_iff.mp ((toOuterMeasure_toReal_pos_iff ν ev).mpr hev)).1.ne'
    have hpE_ne_top : ν.toOuterMeasure ev ≠ ⊤ := toOuterMeasure_ne_top ν ev
    have hJE_mul : ν.toOuterMeasure ev * JE (z, yx) =
        ∑' ω : Ω, if ω ∈ ev ∧ (z, yx) = (Z ω, (Y ω, X ω)) then ν ω else 0 := by
      rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun ω => ?_
      rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, ← div_eq_mul_inv]
      by_cases h1 : ω ∈ ev <;> by_cases h2 : (z, yx) = (Z ω, (Y ω, X ω))
      · simp only [h1, h2, and_self, ↓reduceIte, Set.indicator_of_mem]
        exact ENNReal.mul_div_cancel hpE_ne0 hpE_ne_top
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hsum_split : J (z, yx) = ν.toOuterMeasure ev * JE (z, yx) +
        ∑' ω : Ω, if ω ∉ ev ∧ (z, yx) = (Z ω, (Y ω, X ω)) then ν ω else 0 := by
      rw [hJE_mul, PMF.map_apply, ← tsum_add]
      refine tsum_congr fun ω => ?_
      by_cases h1 : ω ∈ ev <;> by_cases h2 : (z, yx) = (Z ω, (Y ω, X ω)) <;> simp [h1, h2]
    have hfin1 : ν.toOuterMeasure ev * JE (z, yx) ≠ ⊤ :=
      ENNReal.mul_ne_top hpE_ne_top (PMF.apply_ne_top _ _)
    have hfin2 : (∑' ω : Ω, if ω ∉ ev ∧ (z, yx) = (Z ω, (Y ω, X ω)) then ν ω else 0) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (PMF.apply_ne_top J (z, yx)) ?_
      rw [hsum_split]; exact le_add_self
    rw [hsum_split, ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, tsum_fintype,
      ENNReal.toReal_sum (fun ω _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    congr 1
    refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
  -- Per-`z` triangle inequality:
  have hperZ : ∀ z : ζ,
      ((ν.map Z) z).toReal *
        |∑ yx : α × β, (conditionalSnd J z yx).toReal * signVal (f yx.1 yx.2)| ≤
      (ν.toOuterMeasure ev).toReal * (((μE.map Z) z).toReal *
        |∑ yx : α × β, (conditionalSnd JE z yx).toReal * signVal (f yx.1 yx.2)|) +
      ∑ yx : α × β, ∑ ω : Ω,
        if ω ∉ ev ∧ (z, yx) = (Z ω, (Y ω, X ω)) then (ν ω).toReal else 0 := by
    intro z
    have hL : ((ν.map Z) z).toReal *
        |∑ yx : α × β, (conditionalSnd J z yx).toReal * signVal (f yx.1 yx.2)| =
        |∑ yx : α × β, (J (z, yx)).toReal * signVal (f yx.1 yx.2)| := by
      rw [← abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ ((ν.map Z) z).toReal), ← abs_mul,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun yx _ => ?_
      rw [← mul_assoc, ← ENNReal.toReal_mul, ← hJfst, marginal_mul_conditionalSnd]
    have hR1 : (ν.toOuterMeasure ev).toReal * (((μE.map Z) z).toReal *
        |∑ yx : α × β, (conditionalSnd JE z yx).toReal * signVal (f yx.1 yx.2)|) =
        (ν.toOuterMeasure ev).toReal *
          |∑ yx : α × β, (JE (z, yx)).toReal * signVal (f yx.1 yx.2)| := by
      congr 1
      rw [← abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ ((μE.map Z) z).toReal), ← abs_mul,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun yx _ => ?_
      rw [← mul_assoc, ← ENNReal.toReal_mul, ← hJEfst, marginal_mul_conditionalSnd]
    rw [hL, hR1]
    have hsum_eq : ∑ yx : α × β, (J (z, yx)).toReal * signVal (f yx.1 yx.2) =
        (ν.toOuterMeasure ev).toReal *
          (∑ yx : α × β, (JE (z, yx)).toReal * signVal (f yx.1 yx.2)) +
        ∑ yx : α × β, (∑ ω : Ω,
          if ω ∉ ev ∧ (z, yx) = (Z ω, (Y ω, X ω)) then (ν ω).toReal else 0) *
            signVal (f yx.1 yx.2) := by
      simp_rw [hdecomp z, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hsum_eq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    · calc |∑ yx : α × β, (∑ ω : Ω,
              if ω ∉ ev ∧ (z, yx) = (Z ω, (Y ω, X ω)) then (ν ω).toReal else 0) *
              signVal (f yx.1 yx.2)|
          ≤ ∑ yx : α × β, |(∑ ω : Ω,
              if ω ∉ ev ∧ (z, yx) = (Z ω, (Y ω, X ω)) then (ν ω).toReal else 0) *
              signVal (f yx.1 yx.2)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ yx : α × β, ∑ ω : Ω,
              if ω ∉ ev ∧ (z, yx) = (Z ω, (Y ω, X ω)) then (ν ω).toReal else 0 := by
            refine Finset.sum_congr rfl fun yx _ => ?_
            rw [abs_mul, abs_signVal, mul_one, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by
              split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])]
  -- Sum `hperZ` over `z : ζ` and bound `Pr[ev] ≤ 1` and the complement sum `= 1 - Pr[ev]`:
  have hcompl : ∑ z : ζ, ∑ yx : α × β, ∑ ω : Ω,
      (if ω ∉ ev ∧ (z, yx) = (Z ω, (Y ω, X ω)) then (ν ω).toReal else 0) =
      1 - (ν.toOuterMeasure ev).toReal := by
    have hswap : ∑ z : ζ, ∑ yx : α × β, ∑ ω : Ω,
        (if ω ∉ ev ∧ (z, yx) = (Z ω, (Y ω, X ω)) then (ν ω).toReal else 0) =
        ∑ ω : Ω, ∑ z : ζ, ∑ yx : α × β,
          (if ω ∉ ev ∧ (z, yx) = (Z ω, (Y ω, X ω)) then (ν ω).toReal else 0) := by
      rw [Finset.sum_comm]
      have h1 : (∑ yx : α × β, ∑ z : ζ, ∑ ω : Ω,
            if ω ∉ ev ∧ (z, yx) = (Z ω, (Y ω, X ω)) then (ν ω).toReal else 0) =
          ∑ yx : α × β, ∑ ω : Ω, ∑ z : ζ,
            if ω ∉ ev ∧ (z, yx) = (Z ω, (Y ω, X ω)) then (ν ω).toReal else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    have hinner : ∀ ω : Ω, ∑ z : ζ, ∑ yx : α × β,
        (if ω ∉ ev ∧ (z, yx) = (Z ω, (Y ω, X ω)) then (ν ω).toReal else 0) =
        if ω ∉ ev then (ν ω).toReal else 0 := by
      intro ω
      rw [Finset.sum_eq_single (Z ω)]
      · rw [Finset.sum_eq_single (Y ω, X ω)]
        · simp
        · intro p _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hne
        exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    have hpart := toOuterMeasure_toReal_add_compl ν ev
    have hcompl_eq : (∑ ω : Ω, if ω ∉ ev then (ν ω).toReal else 0) =
        (ν.toOuterMeasure evᶜ).toReal := by
      rw [toOuterMeasure_apply_toReal]
      exact Finset.sum_congr rfl fun ω _ => by by_cases h : ω ∈ ev <;> simp [h]
    rw [hcompl_eq]
    linarith
  have hpE_le_one : (ν.toOuterMeasure ev).toReal ≤ 1 := by
    have := toOuterMeasure_toReal_add_compl ν ev
    have hnn : 0 ≤ (ν.toOuterMeasure evᶜ).toReal := ENNReal.toReal_nonneg
    linarith
  calc ∑ z : ζ, ((ν.map Z) z).toReal *
          |∑ yx : α × β, (conditionalSnd J z yx).toReal * signVal (f yx.1 yx.2)|
      ≤ ∑ z : ζ, ((ν.toOuterMeasure ev).toReal * (((μE.map Z) z).toReal *
          |∑ yx : α × β, (conditionalSnd JE z yx).toReal * signVal (f yx.1 yx.2)|) +
          ∑ yx : α × β, ∑ ω : Ω,
            if ω ∉ ev ∧ (z, yx) = (Z ω, (Y ω, X ω)) then (ν ω).toReal else 0) :=
        Finset.sum_le_sum fun z _ => hperZ z
    _ = (ν.toOuterMeasure ev).toReal * (∑ z : ζ, ((μE.map Z) z).toReal *
          |∑ yx : α × β, (conditionalSnd JE z yx).toReal * signVal (f yx.1 yx.2)|) +
        (1 - (ν.toOuterMeasure ev).toReal) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcompl]
    _ ≤ 1 * (∑ z : ζ, ((μE.map Z) z).toReal *
          |∑ yx : α × β, (conditionalSnd JE z yx).toReal * signVal (f yx.1 yx.2)|) +
        (1 - (ν.toOuterMeasure ev).toReal) := by
        exact add_le_add (mul_le_mul_of_nonneg_right hpE_le_one
          (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))) le_rfl
    _ = _ := by rw [one_mul]

/-- **Lemma 3.10 (`lem:comm_lb`, non-asymptotic form)**:
For any 2.5-round Multiphase Communication Game protocol `P` for `innerProductBool` on uniform
`vecS ~ Unif({0,1}^n)^m`, if `P` has message bounds `bU, bPhi, bA`, `B ≥ bPhi / m + bA`,
`0 < α < 1/10`, `α < B`, and `γ : ℝ` satisfies
* `2 γ ≤ (n - bPhi - 10 α - 1) - 2 B / α² - 1`, and
* `bU / ((1 - α)² m) ≤ 2^(-2 γ)`,
then `P.advantage innerProductBool (uniformOfFintype (BitString n)) ≤ 3 * 2^(-γ) + 2 * α`. -/
theorem lemma_comm_lb_nonasymptotic {m n : ℕ} [NeZero m] (P : MultiphaseProtocol25 m n)
    {bU bPhi bA B α γ : ℝ}
    (hU : P.HasMsgUBound bU) (hPhi : P.HasMsgPhiBound bPhi) (hA : P.HasMsgABound bA)
    (hB_ge : bPhi / (m : ℝ) + bA ≤ B) (hα0 : 0 < α) (hα1 : α < 1 / 10) (hB : α < B)
    (hmin : (n : ℝ) + 2 * γ ≤
      ((n : ℝ) - 2 * B / α ^ 2 - 1) + ((n : ℝ) - bPhi - 10 * α - 1))
    (hcorr : bU / ((1 - α) ^ 2 * (m : ℝ)) ≤ (2 : ℝ) ^ (-2 * γ)) :
    P.advantage innerProductBool (uniformOfFintype (BitString n)) ≤
      3 * (2 : ℝ) ^ (-γ) + 2 * α := by
  classical
  set μS := uniformOfFintype (BitString n)
  set ν := P.fullJoint μS
  have hminS : minEntropy μS = (n : ℝ) := by
    rw [minEntropy_uniformOfFintype, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  obtain ⟨E1, E2, _, _, hEQ, hprob, _, havgS⟩ :=
    lemma_min_entropy_s_q P μS hPhi hA hB_ge hα0 hα1 hB
  rw [hminS] at havgS
  have havgX := lemma_min_entropy_x P μS hPhi hα0 hα1 E1 E2 hEQ hprob
  have hcorr_le := lemma_correlation P μS hU (by linarith) E1 E2 hEQ hprob
  set evQ : Set (P.FullOutcome m n) :=
    {o | E1 (P.varW o) = true ∧ E2 (P.varW o, P.varSQ o) = true}
  set μQ := ν.filter evQ hEQ
  have hcomb := lemma_combinatorial_impossibility
    (μQ.map fun o => (P.varZ o, (P.varSQ o, P.varX o))) (fun _ => false)
    (by
      have hm1 : ((μQ.map fun o => (P.varZ o, (P.varSQ o, P.varX o))).map fun t => (t.1, t.2.1)) =
          μQ.map fun o => (P.varZ o, P.varSQ o) := by rw [PMF.map_comp]; rfl
      have hm2 : ((μQ.map fun o => (P.varZ o, (P.varSQ o, P.varX o))).map fun t => (t.1, t.2.2)) =
          μQ.map fun o => (P.varZ o, P.varX o) := by rw [PMF.map_comp]; rfl
      rw [hm1, hm2]
      linarith)
    (hcorr_le.trans hcorr)
  have hstrip_false : ∀ z : P.VarZType m n,
      |∑ sx : BitString n × BitString n,
        (conditionalSnd (μQ.map fun o => (P.varZ o, (P.varSQ o, P.varX o))) z sx).toReal *
          (innerProductSign sx.1 sx.2 * signVal false)| =
      |∑ sx : BitString n × BitString n,
        (conditionalSnd (μQ.map fun o => (P.varZ o, (P.varSQ o, P.varX o))) z sx).toReal *
          innerProductSign sx.1 sx.2| := fun z => by
    simp only [signVal, Bool.false_eq_true, ↓reduceIte, mul_one]
  have hfst_Z : (μQ.map fun o => (P.varZ o, (P.varSQ o, P.varX o))).map Prod.fst =
      μQ.map P.varZ := by rw [PMF.map_comp]; rfl
  rw [hfst_Z] at hcomb
  simp_rw [hstrip_false] at hcomb
  have hadv := claim_advantage P μS innerProductBool
  have hcond := advantage_le_cond_add_compl ν P.varZ P.varSQ P.varX innerProductBool evQ hEQ
  have hcompl_le : 1 - (ν.toOuterMeasure evQ).toReal ≤ 2 * α := by
    have : (1 - α) ^ 2 = 1 - 2 * α + α ^ 2 := by ring
    nlinarith
  linarith

end Papers.arxiv_2603_25914
