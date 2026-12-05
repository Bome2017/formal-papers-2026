module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23162.GeneratorsPS
public import Papers.arxiv_2606_23162.GroupDistance
public import Papers.arxiv_2606_23162.TestersOneSided
public import Papers.arxiv_2606_23162.TestersTwoSidedHom
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sublinear Two-Sided Testers (`Algorithm 2`, Intro Thms 1.1–1.2, `Theorem \ref{TestAbelianGroup}`,
Sec. 5) and Promised-Abelian PS-Model Subclass Tester

Assembles Bshouty's sublinear two-sided property-testing algorithm (`Algorithm 2`,
`main.tex:336-359`) on top of `randomGeneratorsFSProg` (`Õ(√n)` generator discovery),
`checkOSProg` + `findIdProg` (`O((log n)²)` condition checks & candidate identity),
`collisionTestProg` (`Õ(√n)` birthday collision detector, `Lemma \ref{KscK}`),
`homLoopSublinearProg` (`Õ(1/ε)` sublinear homomorphism trials via `evalPsiProg`), and
`finalOutProg` (`conBasisProg` + certified subclass decider `dec`):

* **Repaired FS-model `abelianTester_spec`**: tests `allAbelianClass` in `Õ(√n + 1/ε)` queries and
  RAM steps (Intro Theorem 1.1 & `Theorem \ref{TestAbelianGroup}`, `main.tex:82-86, 360-363`).
* **Repaired FS-model `subclassTester_spec`**: tests any isomorphism-closed abelian subclass `𝒞`
  with certified pure-RAM invariant-factor decider `dec` in time `T` using `Õ(√n + 1/ε)` queries
  and `Õ(√n + 1/ε) + T n` RAM steps (Intro Theorem 1.2 & Sec. 5, `main.tex:93-103, 505-539`),
  instantiated for rank `≤ k`, cyclic groups, `p`-groups, and `ℤ_p`-vector spaces.
* **Promised-abelian PS-model subclass tester (`psPromisedSubclassTester_spec`)**: composes the
  size-oblivious `randomGeneratorsPS` doubling algorithm (`Lemma \ref{AlgGabelian21}`) with pure
  `conBasisProg` + `dec`, deciding `InClassGroup 𝒞 G` on every finite abelian group `G` in
  `Õ(√|G|)` PS-model queries and `Õ(√|G|) + T |G|` RAM steps with success probability `≥ 11/12`.
  (The literal unpromised PS-model testing claims of `main.tex:82-103, 360-363, 505-512` are
  refuted in `LowerBoundsPS.lean`.)

## Main definitions

* `twoSidedPrepProg`, `twoSidedSuffixProg`, `twoSidedTesterProg`, `twoSidedTester`.
* `twoSidedStepBound`, `twoSidedQueryBound`.
* `psPromisedSubclassTester`.

## Main results

* `twoSidedTesterProg_support_bounds`, `twoSidedQueryBound_le_tilde`.
* `abelianTester_spec`, `subclassTester_spec`.
* `tester_rankAtMost`, `tester_cyclic`, `tester_pGroup`, `tester_vectorSpace`.
* `psPromisedSubclassTester_spec`, `psPromisedTester_rankAtMost`, `psPromisedTester_cyclic`,
  `psPromisedTester_pGroup`, `psPromisedTester_vectorSpace`.
* Concrete non-degenerate joint-hypothesis witnesses (`witness_abelianTester_fin4`,
  `witness_subclassTester_z2Sq`, `witness_far_absorbing_fin17`, `witness_psPromised_z2Sq`).
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib

/-! ### Private `PMF.toOuterMeasure` Bind Utilities -/

private theorem pmf_toOuterMeasure_le_one {α : Type*} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  calc ∑' a, S.indicator p a ≤ ∑' a, p a := tsum_le_tsum fun a => Set.indicator_le_self _ _ a
    _ = 1 := PMF.tsum_coe p

private theorem pmf_toOuterMeasure_bind_eq {α β : Type*} (p : PMF α) (f : α → PMF β)
    (S : Set β) :
    (p.bind f).toOuterMeasure S = ∑' a, p a * (f a).toOuterMeasure S := by
  rw [PMF.toOuterMeasure_apply]
  have h1 : ∀ b, S.indicator (p.bind f) b = ∑' a, p a * S.indicator (f a) b := by
    intro b
    by_cases hb : b ∈ S
    · simp only [Set.indicator_of_mem hb, PMF.bind_apply]
    · simp [Set.indicator_of_notMem hb]
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]

private theorem pmf_bind_toOuterMeasure_le_const {α β : Type*} (p : PMF α) (f : α → PMF β)
    (S : Set β) (c : ENNReal)
    (h : ∀ a ∈ p.support, (f a).toOuterMeasure S ≤ c) :
    (p.bind f).toOuterMeasure S ≤ c := by
  rw [pmf_toOuterMeasure_bind_eq]
  calc ∑' a, p a * (f a).toOuterMeasure S
      ≤ ∑' a, p a * c := tsum_le_tsum fun a => by
        by_cases ha : a ∈ p.support
        · exact mul_le_mul_of_nonneg_left (h a ha) bot_le
        · have hz : p a = 0 := by simpa only [PMF.mem_support_iff, not_not] using ha
          simp [hz]
    _ = (∑' a, p a) * c := ENNReal.tsum_mul_right
    _ = c := by rw [PMF.tsum_coe, one_mul]

private theorem pmf_bind_toOuterMeasure_ge_of_set {α β : Type*} (p : PMF α) (f : α → PMF β)
    (A : Set α) (S : Set β)
    (h : ∀ a ∈ A, (f a).toOuterMeasure S = 1) :
    p.toOuterMeasure A ≤ (p.bind f).toOuterMeasure S := by
  rw [PMF.toOuterMeasure_apply, pmf_toOuterMeasure_bind_eq]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ A
  · rw [Set.indicator_of_mem ha, h a ha, mul_one]
  · rw [Set.indicator_of_notMem ha]; exact bot_le

private theorem pmf_bind_toOuterMeasure_le_of_zero {α β : Type*} (p : PMF α) (f : α → PMF β)
    (A : Set α) (S : Set β)
    (h : ∀ a ∈ p.support, a ∉ A → (f a).toOuterMeasure S = 0) :
    (p.bind f).toOuterMeasure S ≤ p.toOuterMeasure A := by
  rw [pmf_toOuterMeasure_bind_eq, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · by_cases hA : a ∈ A
    · rw [Set.indicator_of_mem hA]
      calc p a * (f a).toOuterMeasure S ≤ p a * 1 :=
            mul_le_mul_of_nonneg_left (pmf_toOuterMeasure_le_one (f a) S) bot_le
        _ = p a := mul_one _
    · rw [h a ha hA, mul_zero]; exact bot_le
  · have hz : p a = 0 := by simpa only [PMF.mem_support_iff, not_not] using ha
    simp [hz]

private theorem osValid_of_eq {n : ℕ} {s₀ s : RAMState} (hOS : OSValid n s₀)
    (hT : s.regs regT = s₀.regs regT) (hK : s.arrs arrK = s₀.arrs arrK)
    (hL : s.arrs arrL = s₀.arrs arrL) (hG : s.arrs arrGen = s₀.arrs arrGen) : OSValid n s :=
  ⟨hT.symm ▸ hOS.1,
   fun i hi => by rw [hT] at hi; rw [hK]; exact hOS.2.1 i hi,
   by rw [hT, hK]; exact hOS.2.2.1,
   fun i hi j hji => by rw [hT] at hi ⊢; rw [hL, hK]; exact hOS.2.2.2.1 i hi j hji,
   fun i hi j hj hij => by rw [hT] at hi hj ⊢; rw [hL]; exact hOS.2.2.2.2.1 i hi j hj hij,
   fun i hi => by rw [hT] at hi; rw [hG]; exact hOS.2.2.2.2.2 i hi⟩

private theorem inClassGroup_monomialGroup_cast' {𝒞 : AbelianClass}
    {t1 t2 : ℕ} (ht : t1 = t2) {K1 : Fin t1 → ℕ} {K2 : Fin t2 → ℕ}
    {L1 : Fin t1 → Fin t1 → ℕ} {L2 : Fin t2 → Fin t2 → ℕ}
    {hK1 : ∀ i, 0 < K1 i} {hK2 : ∀ i, 0 < K2 i}
    (hKe : ∀ i : Fin t1, K1 i = K2 (i.cast ht))
    (hLe : ∀ i j : Fin t1, L1 i j = L2 (i.cast ht) (j.cast ht)) :
    InClassGroup 𝒞 (MonomialGroup K1 L1 hK1) ↔ InClassGroup 𝒞 (MonomialGroup K2 L2 hK2) := by
  subst ht
  have hKf : K1 = K2 := funext hKe
  have hLf : L1 = L2 := funext fun i => funext fun j => hLe i j
  subst hKf hLf; rfl

/-! ### Algorithm 2 Program Definitions and Bounds -/

/-- Deterministic FS-RAM preparation stage of Algorithm 2 (`main.tex:342-350`): verifies `OSValid n`
via `checkOSProg n`, computes the candidate identity handle via `findIdProg n` if valid, and sets
`regTestAcc := 1` (or `0` if invalid). -/
def twoSidedPrepProg (n : ℕ) : RAMStmt :=
  ramSeq
    [ checkOSProg n,
      .ite (.reg regOSOk)
        (ramSeq [findIdProg n, .assign regTestAcc (.const 1)])
        (.assign regTestAcc (.const 0)) ]

/-- `twoSidedPrepProg n` is deterministic in the FS-model (`.rand`- and `.oracleSample`-free). -/
theorem twoSidedPrepProg_isDetFS (n : ℕ) : (twoSidedPrepProg n).IsDetFS :=
  ⟨(checkOSProg_isPure n).isDetFS, ⟨⟨findIdProg_isDetFS n, trivial⟩, trivial⟩⟩

/-- Suffix of Algorithm 2 after `randomGeneratorsFSProg n`: `twoSidedPrepProg n`,
`collisionTestProg n`, `homLoopSublinearProg n R`, and `finalOutProg runSub`. -/
def twoSidedSuffixProg (n R : ℕ) (runSub : Option RAMStmt) : RAMStmt :=
  ramSeq
    [ twoSidedPrepProg n,
      collisionTestProg n,
      homLoopSublinearProg n R,
      finalOutProg runSub ]

/-- Full Algorithm 2 Oracle RAM program (`main.tex:336-359`): runs `randomGeneratorsFSProg n`
followed by `twoSidedSuffixProg n R runSub`. -/
def twoSidedTesterProg (n R : ℕ) (runSub : Option RAMStmt) : RAMStmt :=
  ramSeq [randomGeneratorsFSProg n, twoSidedSuffixProg n R runSub]

/-- Two-sided sublinear FS-model tester compiled from `twoSidedTesterProg` with
`R = ⌈288 / ε⌉` homomorphism trials (`main.tex:336-363`). -/
noncomputable def twoSidedTester (n : ℕ) [NeZero n] (ε : ℝ) (runSub : Option RAMStmt) :
    FSTester n :=
  let R := Nat.ceil (288 / ε)
  (twoSidedTesterProg n R runSub).compileFS n RAMState.empty >>= fun res =>
    pure (decide (res.1.regs regOut ≠ 0))

/-- Worst-case RAM step bound for `twoSidedTesterProg n R runSub` (`Õ(√n + R) + T n`). -/
@[expose]
def twoSidedStepBound (n R : ℕ) (T : ℕ → ℕ) : ℕ :=
  let L := Nat.log 2 n + 1
  fsGenStepBound n + (50 * L ^ 2 + 35 * L + 120) +
    collisionStepBound n + (9 + R * (homTrialSublinearStepBound n + 7)) +
    (conBasisStepBound n + T n) + 20

/-- Worst-case Cayley-table query bound for `twoSidedTesterProg n R runSub` (`Õ(√n + R)`). -/
@[expose]
def twoSidedQueryBound (n R : ℕ) : ℕ :=
  fsGenQueryBound n + 2 * (Nat.log 2 n + 1) +
    collisionQueryBound n + R * homTrialSublinearQueryBound n

/-- Explicit `Õ(√n + R)` upper bound on `twoSidedQueryBound n R`:
`O(√n · (log n + 5)³ + R · (log n + 1)²)`. -/
theorem twoSidedQueryBound_le_tilde (n R : ℕ) :
    twoSidedQueryBound n R ≤
      3000 * (Nat.sqrt n + 1) * (Nat.log 2 n + 5) ^ 3 +
      R * (6 * (Nat.log 2 n + 1) ^ 2 + 1) := by
  set B := Nat.sqrt n + 1
  set L := Nat.log 2 n + 5
  have h1 : fsGenQueryBound n ≤ 160 * B * L ^ 3 := fsGenQueryBound_le_tildeSqrt n
  have hCol : collisionQueryBound n ≤ 2400 * B * L ^ 3 := by
    rw [collisionQueryBound_eq, birthdaySamples_eq]
    have hlog : Nat.log 2 n ≤ L := by omega
    have hlog1 : Nat.log 2 n + 1 ≤ L := by omega
    have h1L : 1 ≤ L := by omega
    have hL2L3 : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right h1L (by omega)
    have hmul : Nat.log 2 n * (2 * (Nat.log 2 n + 1)) ≤ 2 * L ^ 3 := by
      calc Nat.log 2 n * (2 * (Nat.log 2 n + 1))
          ≤ L * (2 * L) := Nat.mul_le_mul hlog (Nat.mul_le_mul_left 2 hlog1)
        _ = 2 * L ^ 2 := by ring
        _ ≤ 2 * L ^ 3 := Nat.mul_le_mul_left 2 hL2L3
    calc 1200 * B * (Nat.log 2 n * (2 * (Nat.log 2 n + 1)))
        ≤ 1200 * B * (2 * L ^ 3) := Nat.mul_le_mul_left _ hmul
      _ = 2400 * B * L ^ 3 := by ring
  have hLog : 2 * (Nat.log 2 n + 1) ≤ 100 * B * L ^ 3 := by
    have hB1 : 1 ≤ B := by omega
    have hL1 : 1 ≤ L := by omega
    have hL13 : L ≤ L ^ 3 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 3 := Nat.pow_le_pow_right hL1 (by omega)
    have hBL : L ≤ B * L ^ 3 := le_trans hL13 (Nat.le_mul_of_pos_left _ hB1)
    calc 2 * (Nat.log 2 n + 1) ≤ 2 * L := by omega
      _ ≤ 100 * (B * L ^ 3) := by omega
      _ = 100 * B * L ^ 3 := by ring
  have hHom : R * homTrialSublinearQueryBound n ≤ R * (6 * (Nat.log 2 n + 1) ^ 2 + 1) := by
    refine Nat.mul_le_mul_left R ?_
    rw [homTrialSublinearQueryBound_eq]
    have hle : Nat.log 2 n ≤ Nat.log 2 n + 1 := Nat.le_succ _
    have hmul : Nat.log 2 n * (2 * (Nat.log 2 n + 1)) ≤ 2 * (Nat.log 2 n + 1) ^ 2 := by
      calc Nat.log 2 n * (2 * (Nat.log 2 n + 1))
          ≤ (Nat.log 2 n + 1) * (2 * (Nat.log 2 n + 1)) := Nat.mul_le_mul_right _ hle
        _ = 2 * (Nat.log 2 n + 1) ^ 2 := by ring
    omega
  unfold twoSidedQueryBound
  change fsGenQueryBound n + 2 * (Nat.log 2 n + 1) + collisionQueryBound n +
      R * homTrialSublinearQueryBound n ≤
    3000 * B * L ^ 3 + R * (6 * (Nat.log 2 n + 1) ^ 2 + 1)
  have hSum : 160 * B * L ^ 3 + 100 * B * L ^ 3 + 2400 * B * L ^ 3 ≤ 3000 * B * L ^ 3 := by
    have : 160 * B * L ^ 3 + 100 * B * L ^ 3 + 2400 * B * L ^ 3 = 2660 * (B * L ^ 3) := by ring
    have : 3000 * B * L ^ 3 = 3000 * (B * L ^ 3) := by ring
    omega
  omega

/-! ### Deterministic Specification & Support Bounds for `twoSidedPrepProg` -/

private theorem twoSidedPrepProg_detH_bounds {G : Type} {opG : G → G → G}
    (O : DetHandleOracle G opG) {n : ℕ} [NeZero n] (s₀ : RAMState) (ω₀ : O.Ω) :
    let res := (twoSidedPrepProg n).execDetH O s₀ ω₀
    (res.1.regs regTestAcc = 0 ∨ (res.1.regs regTestAcc = 1 ∧ OSValid n res.1)) ∧
    res.2.2.1 ≤ 50 * (Nat.log 2 n + 1) ^ 2 + 35 * (Nat.log 2 n + 1) + 120 ∧
    res.2.2.2 ≤ 2 * (Nat.log 2 n + 1) := by
  have hOS := checkOSProg_spec n s₀
  rcases hcos : (checkOSProg n).execPure s₀ with ⟨s1, c1⟩
  rw [hcos] at hOS; dsimp only at hOS
  obtain ⟨h101, h1Iff, h1Arr, h1Reg, h1C⟩ := hOS
  have hstep : (twoSidedPrepProg n).execDetH O s₀ ω₀ =
      let r2 := (RAMStmt.ite (.reg regOSOk)
        (ramSeq [findIdProg n, .assign regTestAcc (.const 1)])
        (.assign regTestAcc (.const 0))).execDetH O s1 ω₀
      (r2.1, r2.2.1, c1 + r2.2.2.1, r2.2.2.2) := by
    simp only [twoSidedPrepProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq,
      RAMStmt.execDetH_pure _ (checkOSProg_isPure n), hcos, zero_add]
  rw [hstep]; dsimp only
  rw [execDetH_ite]
  by_cases hok : s1.regs regOSOk = 1
  · have hc : (RAMExpr.reg regOSOk).eval s1 ≠ 0 := by simp [hok]
    split_ifs
    have hV0 : OSValid n s₀ := h1Iff.mp hok
    have hFB := findIdProg_detH_bounds O (n := n) s1 ω₀
    rcases hf : (findIdProg n).execDetH O s1 ω₀ with ⟨s2, ω2, c2, q2⟩
    rw [hf] at hFB; dsimp only at hFB
    simp only [ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, hf, execDetH_assign,
      RAMExpr.eval_const, RAMExpr.cost_const, RAMExpr.cost_reg, add_zero]
    refine ⟨Or.inr ⟨by simp, ?_⟩, by omega, hFB.2.2.2.2⟩
    exact osValid_of_eq hV0
      (by simp [hFB.2.1 regT (by decide) (Or.inl (by decide)), h1Reg regT (Or.inl (by decide))])
      (by simp [hFB.1, h1Arr]) (by simp [hFB.1, h1Arr]) (by simp [hFB.1, h1Arr])
  · have h0 : s1.regs regOSOk = 0 := h101.resolve_right hok
    have hc : ¬ (RAMExpr.reg regOSOk).eval s1 ≠ 0 := by simp [h0]
    split_ifs
    simp only [execDetH_assign, RAMExpr.eval_const, RAMExpr.cost_const, RAMExpr.cost_reg]
    exact ⟨Or.inl (by simp), by omega, Nat.zero_le _⟩

private theorem twoSidedPrepProg_execDetFS_spec {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (s₀ : RAMState) :
    let res := (twoSidedPrepProg n).execDetFS op s₀
    (res.1.regs regTestAcc = 0 ∨ res.1.regs regTestAcc = 1) ∧
    (res.1.regs regTestAcc = 1 ↔ OSValid n s₀) ∧
    (res.1.regs regTestAcc = 1 →
      OSValid n res.1 ∧
      res.1.regs regT = s₀.regs regT ∧
      res.1.arrs arrK = s₀.arrs arrK ∧
      res.1.arrs arrL = s₀.arrs arrL ∧
      res.1.arrs arrGen = s₀.arrs arrGen ∧
      res.1.regs regTestId = ((findIdProg n).execDetFS op ((checkOSProg n).execPure s₀).1).1.regs
        regTestId) := by
  have hOS := checkOSProg_spec n s₀
  rcases hcos : (checkOSProg n).execPure s₀ with ⟨s1, c1⟩
  rw [hcos] at hOS; dsimp only at hOS
  obtain ⟨h101, h1Iff, h1Arr, h1Reg, _⟩ := hOS
  have hstep : (twoSidedPrepProg n).execDetFS op s₀ =
      let r2 := (RAMStmt.ite (.reg regOSOk)
        (ramSeq [findIdProg n, .assign regTestAcc (.const 1)])
        (.assign regTestAcc (.const 0))).execDetFS op s1
      (r2.1, c1 + r2.2.1, r2.2.2) := by
    simp only [twoSidedPrepProg, ramSeq_cons_cons, ramSeq_singleton, execDetFS_assign,
      execDetFS_seq, execDetFS_ite, RAMStmt.execDetFS_pure _ (checkOSProg_isPure n), hcos,
      zero_add]
  rw [hstep]; simp only [execDetFS_assign, execDetFS_ite]
  by_cases hok : s1.regs regOSOk = 1
  · have hc : (RAMExpr.reg regOSOk).eval s1 ≠ 0 := by simp [hok]
    split_ifs
    have hV0 : OSValid n s₀ := h1Iff.mp hok
    have hFB := findIdProg_bounds op s1
    rcases hf : (findIdProg n).execDetFS op s1 with ⟨s2, c2, q2⟩
    rw [hf] at hFB; dsimp only at hFB
    simp only [ramSeq_cons_cons, ramSeq_singleton, execDetFS_assign, execDetFS_seq, hf,
      RAMExpr.eval_const]
    have hT : s2.regs regT = s₀.regs regT :=
      (hFB.2.1 regT (by decide) (Or.inl (by decide))).trans (h1Reg regT (Or.inl (by decide)))
    have hA : s2.arrs = s₀.arrs := hFB.1.trans h1Arr
    refine ⟨Or.inr (by simp), by simp [hV0], fun _ =>
      ⟨osValid_of_eq hV0 (by simp [hT])
         (by simp [hA]) (by simp [hA]) (by simp [hA]),
       by simp [hT], by simp [hA], by simp [hA], by simp [hA],
       by simp⟩⟩
  · have h0 : s1.regs regOSOk = 0 := h101.resolve_right hok
    have hc : ¬ (RAMExpr.reg regOSOk).eval s1 ≠ 0 := by simp [h0]
    split_ifs
    simp only [RAMExpr.eval_const]
    refine ⟨Or.inl (by simp), by rw [RAMState.setReg_regs_same, ← h1Iff, h0],
      fun h => by simp at h⟩

/-- Worst-case `Õ(√n + R) + T n` RAM step and `Õ(√n + R)` query bounds on every execution path in
support of `twoSidedTesterProg n R runSub`. -/
theorem twoSidedTesterProg_support_bounds {n : ℕ} [NeZero n] (R : ℕ) (runSub : Option RAMStmt)
    (T : ℕ → ℕ) (hp : ∀ dec, runSub = some dec → dec.IsPure)
    (hfinC : ∀ (s : RAMState), (s.regs regTestAcc ≠ 0 → OSValid n s) →
      ((finalOutProg runSub).execPure s).2 ≤ conBasisStepBound n + T n) :
    ∀ res ∈ ((twoSidedTesterProg n R runSub).compileFS n RAMState.empty).support,
      res.2.1 ≤ twoSidedStepBound n R T ∧ res.2.2 ≤ twoSidedQueryBound n R := by
  intro res hres
  simp only [twoSidedTesterProg, twoSidedSuffixProg, ramSeq_cons_cons, ramSeq_singleton] at hres
  obtain ⟨s1, c1, q1, sr1, cr1, qr1, hGen, hSuf, hEq1⟩ :=
    (fsSupportModel n).of_seq _ _ _ _ hres
  subst hEq1
  have hGenB := randomGeneratorsFSProg_support_bounds n RAMState.empty hGen
  obtain ⟨s2, c2, q2, sr2, cr2, qr2, hPrep, hRest2, hEq2⟩ :=
    (fsSupportModel n).of_seq _ _ _ _ hSuf
  simp only [Prod.mk.injEq] at hEq2; obtain ⟨rfl, rfl, rfl⟩ := hEq2
  obtain ⟨tapeP, htP⟩ := (fsSupportModel n).of_detFS (twoSidedPrepProg_isDetFS n) _ _ hPrep
  have hPB := twoSidedPrepProg_detH_bounds tapeHandleOracle (n := n) s1 tapeP
  rw [htP] at hPB; dsimp only at hPB
  obtain ⟨s3, c3, q3, sr3, cr3, qr3, hCol, hRest3, hEq3⟩ :=
    (fsSupportModel n).of_seq _ _ _ _ hRest2
  simp only [Prod.mk.injEq] at hEq3; obtain ⟨rfl, rfl, rfl⟩ := hEq3
  have hCB := collisionTestProg_support_bounds s2 hPB.1 (s3, c3, q3) hCol
  obtain ⟨s4, c4, q4, sr4, cr4, qr4, hHom, hFin, hEq4⟩ :=
    (fsSupportModel n).of_seq _ _ _ _ hRest3
  simp only [Prod.mk.injEq] at hEq4; obtain ⟨rfl, rfl, rfl⟩ := hEq4
  have hHB := homLoopSublinearProg_support_bounds R s3 hCB.1 (s4, c4, q4) hHom
  simp only [fsSupportModel_mem] at hFin
  rw [RAMStmt.compileFS_pure (finalOutProg_isPure runSub hp)] at hFin
  simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hFin
  obtain ⟨rfl, rfl, rfl⟩ := hFin
  have hFC := hfinC s4 fun hne => by
    rcases hHB.1 with h0 | ⟨_, hOS⟩
    · exact absurd h0 hne
    · exact hOS
  dsimp only at hGenB hCB hHB ⊢
  refine ⟨?_, ?_⟩
  · unfold twoSidedStepBound; dsimp only
    have := hGenB.2.2.1; have := hPB.2.1; have := hCB.2.1; have := hHB.2.1; omega
  · unfold twoSidedQueryBound
    have := hGenB.2.2.2; have := hPB.2.2; have := hCB.2.2; have := hHB.2.2; omega

/-! ### Exact Evaluation Form & Soundness/Completeness of Algorithm 2 -/

private theorem twoSidedTester_evalForm {n : ℕ} [NeZero n] (ε : ℝ) (runSub : Option RAMStmt)
    (hp : ∀ dec, runSub = some dec → dec.IsPure) (op : Fin n → Fin n → Fin n) :
    let R := Nat.ceil (288 / ε)
    let suffixPMF (s1 : RAMState) : PMF (RAMState × ℕ × ℕ) :=
      let s2 := ((twoSidedPrepProg n).execDetFS op s1).1
      (fsEval ((collisionTestProg n).compileFS n s2) op).bind fun r3 =>
        fsEval ((homLoopSublinearProg n R).compileFS n r3.1) op
    fsEval (twoSidedTester n ε runSub) op true =
      ((fsEval ((randomGeneratorsFSProg n).compileFS n RAMState.empty) op).bind
        fun r1 => suffixPMF r1.1).toOuterMeasure
        {r | ((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0} := by
  intro R suffixPMF
  have hSuffixEq : ∀ s1 : RAMState,
      (fsEval ((twoSidedSuffixProg n R runSub).compileFS n s1) op).map
        (fun r => decide (r.1.regs regOut ≠ 0)) =
      (suffixPMF s1).map (fun r =>
        decide (((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0)) := by
    intro s1
    simp only [twoSidedSuffixProg, ramSeq_cons_cons, ramSeq_singleton, suffixPMF]
    rw [RAMStmt.compileFS_seq, fsEval_bind,
      RAMStmt.fsEval_compileFS_of_isDetFS op (twoSidedPrepProg_isDetFS n), PMF.pure_bind,
      fsEval_bind, RAMStmt.compileFS_seq, fsEval_bind, PMF.bind_bind, PMF.map_bind, PMF.map_bind]
    congr 1; funext r3
    simp only [fsEval_bind, RAMStmt.compileFS_seq,
      RAMStmt.compileFS_pure (finalOutProg_isPure runSub hp), fsEval_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind]
    rfl
  have hEval : fsEval (twoSidedTester n ε runSub) op =
      ((fsEval ((randomGeneratorsFSProg n).compileFS n RAMState.empty) op).bind
        fun r1 => suffixPMF r1.1).map
        (fun r => decide (((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0)) := by
    simp only [twoSidedTester, twoSidedTesterProg, ramSeq_cons_cons, ramSeq_singleton]
    rw [fsEval_bind, RAMStmt.compileFS_seq, fsEval_bind, PMF.bind_bind, PMF.map_bind]
    congr 1; funext r1
    rw [fsEval_bind, PMF.bind_bind, ← hSuffixEq r1.1, PMF.map]
    congr 1; funext r2
    rw [fsEval_pure, PMF.pure_bind, fsEval_pure]; rfl
  rw [hEval]
  have htrue : ∀ (p : PMF (RAMState × ℕ × ℕ)) (f : RAMState × ℕ × ℕ → Bool),
      p.map f true = p.toOuterMeasure {r | f r = true} := by
    intro p f
    rw [PMF.map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun r => ?_
    by_cases h : f r = true
    · simp [h]
    · simp only [Set.indicator_of_notMem (show r ∉ {x | f x = true} from h), Ne.symm h, ↓reduceIte]
  rw [htrue]
  congr 1; ext r; simp

private theorem osValid_of_isFullGenPSInv {n : ℕ} [NeZero n] (g : CommGroup (Fin n))
    {s : RAMState}
    (hFull : IsFullGenPSInv (fsOnGroupRandOracle g (fun _ _ => rfl)).toDetHandleOracle s ()) :
    OSValid n s ∧
    ∀ i : Fin (s.regs regT),
      ((onGroupEquiv g).symm ⟨s.arrs arrGen i.val,
        by
          obtain ⟨inv, _, _, _, _, _, hKL, _⟩ := hFull
          have hgi := inv.hGen (i.cast hKL.1)
          rw [fsOnGroupRandOracle_decode] at hgi
          split_ifs at hgi with hlt
          · exact hlt⟩) ^ (s.arrs arrK i.val) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (s.regs regT) => j < i),
        ((onGroupEquiv g).symm ⟨s.arrs arrGen j.val,
          by
            obtain ⟨inv, _, _, _, _, _, hKL, _⟩ := hFull
            have hgj := inv.hGen (j.cast hKL.1)
            dsimp only [fsOnGroupRandOracle] at hgj
            split_ifs at hgj with hlt
            · exact hlt⟩) ^ (s.arrs arrL (i.val * s.regs regT + j.val)) := by
  obtain ⟨inv, _, _, _, htLog, hprod, hKL, _⟩ := hFull
  have hcard : Fintype.card (OnGroup g) = n := by
    rw [Fintype.card_congr (onGroupEquiv g), Fintype.card_fin]
  rw [hcard] at htLog hprod
  have hGenLt : ∀ i : Fin inv.t, s.arrs arrGen i.val < n := fun i => by
    have hgi := inv.hGen i
    rw [fsOnGroupRandOracle_decode] at hgi
    split_ifs at hgi with hlt
    · exact hlt
  have hGenEq : ∀ i : Fin inv.t,
      (onGroupEquiv g).symm ⟨s.arrs arrGen i.val, hGenLt i⟩ = inv.a i := fun i => by
    have hgi := inv.hGen i
    rw [fsOnGroupRandOracle_decode] at hgi
    simp only [hGenLt i, ↓reduceDIte] at hgi
    rw [onGroupEquiv_symm_apply]
    exact Option.some.inj hgi
  have hOS : OSValid n s := by
    refine ⟨hKL.1.symm ▸ htLog,
      fun i hi => by
        have hi' : i < inv.t := hKL.1 ▸ hi
        rw [hKL.2.1 ⟨i, hi'⟩]; exact inv.hK2 ⟨i, hi'⟩,
      ?_,
      fun i hi j hji => by
        have hi' : i < inv.t := hKL.1 ▸ hi
        have hj' : j < inv.t := by omega
        rw [hKL.1, hKL.2.2 ⟨i, hi'⟩ ⟨j, hj'⟩, hKL.2.1 ⟨j, hj'⟩]
        exact inv.hLlt ⟨i, hi'⟩ ⟨j, hj'⟩ hji,
      fun i hi j hj hij => by
        have hi' : i < inv.t := hKL.1 ▸ hi
        have hj' : j < inv.t := hKL.1 ▸ hj
        rw [hKL.1, hKL.2.2 ⟨i, hi'⟩ ⟨j, hj'⟩]
        exact inv.hLzero ⟨i, hi'⟩ ⟨j, hj'⟩ hij,
      fun i hi => hGenLt ⟨i, hKL.1 ▸ hi⟩⟩
    rw [hKL.1, ← Fin.prod_univ_eq_prod_range (fun j => s.arrs arrK j) inv.t]
    calc ∏ i : Fin inv.t, s.arrs arrK i.val = ∏ i : Fin inv.t, inv.K i :=
          Finset.prod_congr rfl fun i _ => hKL.2.1 i
      _ = n := hprod
  refine ⟨hOS, fun i => ?_⟩
  have hrelI := inv.hrel (i.cast hKL.1)
  have hLhs : (onGroupEquiv g).symm ⟨s.arrs arrGen i.val, hGenLt (i.cast hKL.1)⟩ =
      inv.a (i.cast hKL.1) := hGenEq (i.cast hKL.1)
  have hKeq : s.arrs arrK i.val = inv.K (i.cast hKL.1) := hKL.2.1 (i.cast hKL.1)
  rw [hLhs, hKeq, hrelI]
  refine Finset.prod_bij (fun j _ => j.cast hKL.1.symm) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.cast hKL.1, ?_, by ext; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj
  · intro j _
    have hLeq : s.arrs arrL (i.val * s.regs regT + j.val) = inv.L (i.cast hKL.1) j := by
      have h1 : i.val * s.regs regT + j.val = (i.cast hKL.1).val * inv.t + j.val := by
        simp [hKL.1]
      rw [h1]; exact hKL.2.2 (i.cast hKL.1) j
    have hGeq : (onGroupEquiv g).symm ⟨s.arrs arrGen j.val, hGenLt j⟩ = inv.a j := hGenEq j
    simp only [Fin.val_cast, hLeq, hGeq]

private theorem twoSidedTester_complete {n : ℕ} [NeZero n] {𝒞 : AbelianClass}
    (h𝒞 : IsIsoClosed 𝒞) (ε : ℝ) (runSub : Option RAMStmt) (T : ℕ → ℕ)
    (hp : ∀ dec, runSub = some dec → dec.IsPure)
    (hfinSpec : ∀ (s : RAMState) (hOS : s.regs regTestAcc ≠ 0 → OSValid n s),
      ((finalOutProg runSub).execPure s).2 ≤ conBasisStepBound n + T n ∧
      (s.regs regTestAcc = 0 → ((finalOutProg runSub).execPure s).1.regs regOut = 0) ∧
      (∀ hacc : s.regs regTestAcc ≠ 0,
        let hV := hOS hacc
        let t := s.regs regT
        let K : Fin t → ℕ := fun i => s.arrs arrK i.val
        let L : Fin t → Fin t → ℕ := fun i j => s.arrs arrL (i.val * t + j.val)
        let hK : ∀ i, 0 < K i := fun i =>
          Nat.lt_of_lt_of_le (by decide : 0 < 2) (hV.2.1 i.val i.isLt)
        (((finalOutProg runSub).execPure s).1.regs regOut ≠ 0 ↔
          InClassGroup 𝒞 (MonomialGroup K L hK))))
    (op : Fin n → Fin n → Fin n) (hIn : InClass 𝒞 op) :
    2 / 3 ≤ fsAcceptProb (twoSidedTester n ε runSub) op := by
  set R := Nat.ceil (288 / ε)
  obtain ⟨g, hgop, hInG⟩ := inClass_iff.mp hIn
  have hop : op = g.mul := funext fun x => funext fun y => (hgop x y).symm
  subst hop
  rw [fsAcceptProb_eq, twoSidedTester_evalForm ε runSub hp g.mul]
  have hGen := (randomGeneratorsFSProg_spec g (fun _ _ => rfl)).2.2
  have h11 : (11 / 12 : ENNReal) ≤
      ((fsEval ((randomGeneratorsFSProg n).compileFS n RAMState.empty) g.mul).bind fun r1 =>
        let s2 := ((twoSidedPrepProg n).execDetFS g.mul r1.1).1
        (fsEval ((collisionTestProg n).compileFS n s2) g.mul).bind fun r3 =>
          fsEval ((homLoopSublinearProg n R).compileFS n r3.1) g.mul).toOuterMeasure
        {r | ((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0} := by
    refine hGen.trans (pmf_bind_toOuterMeasure_ge_of_set _ _ _ _ ?_)
    intro r1 hFull
    set s1 := r1.1
    obtain ⟨hOS1, hrel1⟩ := osValid_of_isFullGenPSInv g hFull
    have hPrep := twoSidedPrepProg_execDetFS_spec g.mul s1
    set s2 := ((twoSidedPrepProg n).execDetFS g.mul s1).1
    have hAcc2 : s2.regs regTestAcc = 1 := hPrep.2.1.mpr hOS1
    obtain ⟨hOS2, hT2, hK2, hL2, hG2, hId2⟩ := hPrep.2.2 hAcc2
    have hIdEq : s2.regs regTestId = (1 : OnGroup g).val := by
      rw [hId2]
      have hcos := checkOSProg_spec n s1
      set sC := ((checkOSProg n).execPure s1).1
      have hOSC : OSValid n sC := osValid_of_eq hOS1
        (hcos.2.2.2.1 regT (Or.inl (by decide)))
        (congrArg (· arrK) hcos.2.2.1) (congrArg (· arrL) hcos.2.2.1)
        (congrArg (· arrGen) hcos.2.2.1)
      refine findIdProg_spec g sC hOSC fun h0 => ?_
      have h01 : 0 < s1.regs regT := by
        simpa [sC, hcos.2.2.2.1 regT (Or.inl (by decide))] using h0
      have hr0 := hrel1 ⟨0, h01⟩
      have hfilt : Finset.univ.filter (fun j : Fin (s1.regs regT) => j < ⟨0, h01⟩) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_lt]
        exact Nat.zero_le j.val
      rw [hfilt, Finset.prod_empty] at hr0
      have hG0 : sC.arrs arrGen 0 = s1.arrs arrGen 0 := congrFun (congrArg (· arrGen) hcos.2.2.1) 0
      have hK0 : sC.arrs arrK 0 = s1.arrs arrK 0 := congrFun (congrArg (· arrK) hcos.2.2.1) 0
      simpa only [hG0, hK0] using hr0
    have hrel2 : ∀ i : Fin (s2.regs regT),
        ((onGroupEquiv g).symm ⟨s2.arrs arrGen i.val, hOS2.2.2.2.2.2 i.val i.isLt⟩) ^
          (s2.arrs arrK i.val) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin (s2.regs regT) => j < i),
          ((onGroupEquiv g).symm ⟨s2.arrs arrGen j.val, hOS2.2.2.2.2.2 j.val j.isLt⟩) ^
            (s2.arrs arrL (i.val * s2.regs regT + j.val)) := by
      intro i
      have hr := hrel1 (i.cast hT2)
      have hGi : s2.arrs arrGen i.val = s1.arrs arrGen i.val := congrFun hG2 i.val
      have hKi : s2.arrs arrK i.val = s1.arrs arrK i.val := congrFun hK2 i.val
      have hProdEq :
          (∏ j ∈ Finset.univ.filter (fun j : Fin (s1.regs regT) => j < i.cast hT2),
            ((onGroupEquiv g).symm ⟨s1.arrs arrGen j.val, hOS1.2.2.2.2.2 j.val j.isLt⟩) ^
              (s1.arrs arrL ((i.cast hT2).val * s1.regs regT + j.val))) =
          (∏ j ∈ Finset.univ.filter (fun j : Fin (s2.regs regT) => j < i),
            ((onGroupEquiv g).symm ⟨s2.arrs arrGen j.val, hOS2.2.2.2.2.2 j.val j.isLt⟩) ^
              (s2.arrs arrL (i.val * s2.regs regT + j.val))) := by
        refine Finset.prod_bij (fun j _ => j.cast hT2.symm)
          (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨j.cast hT2, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj,
            by ext; simp⟩)
          (fun j _ => by
            have hGj : s2.arrs arrGen j.val = s1.arrs arrGen j.val := congrFun hG2 j.val
            have hidx : i.val * s2.regs regT + j.val = i.val * s1.regs regT + j.val :=
              congrArg (· + j.val) (congrArg (i.val * ·) hT2)
            have hLj : s2.arrs arrL (i.val * s2.regs regT + j.val) =
                s1.arrs arrL (i.val * s1.regs regT + j.val) := by
              rw [hidx]; exact congrFun hL2 _
            simp only [Fin.val_cast, hGj, hLj])
      simpa only [hGi, hKi, Fin.val_cast] using hr.trans hProdEq
    obtain ⟨inv, _, _, _, _, _, hKL, hbijInv⟩ := hFull
    set t2 := s2.regs regT
    let K2 : Fin t2 → ℕ := fun i => s2.arrs arrK i.val
    let L2 : Fin t2 → Fin t2 → ℕ := fun i j => s2.arrs arrL (i.val * t2 + j.val)
    let hK2p : ∀ i, 0 < K2 i := fun i =>
      Nat.lt_of_lt_of_le (by decide : 0 < 2) (hOS2.2.1 i.val i.isLt)
    let a2 : Fin t2 → OnGroup g := fun i =>
      (onGroupEquiv g).symm ⟨s2.arrs arrGen i.val, hOS2.2.2.2.2.2 i.val i.isLt⟩
    have hprod2 : ∏ i : Fin t2, K2 i = n := hOS2.toData.2.2.1
    have hEvalHom : ∀ c : Fin n,
        evalPsiFn g.mul s2 c =
          onGroupEquiv g (evalHom K2 L2 hK2p a2 hrel2
            ((monomialCodeEquiv K2 L2 hK2p).symm (c.cast hprod2.symm))) :=
      fun c => evalPsiFn_eq_evalHom g s2 hOS2 hIdEq hrel2 c
    have hbij2 : Function.Bijective (evalHom K2 L2 hK2p a2 hrel2) := by
      have htEq : t2 = inv.t := hT2.trans hKL.1
      have hKeq : ∀ i : Fin t2, K2 i = inv.K (i.cast htEq) := fun i =>
        (congrFun hK2 i.val).trans (hKL.2.1 (i.cast htEq))
      have hLeq : ∀ i j : Fin t2, L2 i j = inv.L (i.cast htEq) (j.cast htEq) := fun i j => by
        dsimp only [L2]
        rw [congrFun hL2 _, show i.val * t2 + j.val = (i.cast htEq).val * inv.t + (j.cast htEq).val
          by simp [htEq]]
        exact hKL.2.2 (i.cast htEq) (j.cast htEq)
      have hAeq : ∀ i : Fin t2, a2 i = inv.a (i.cast htEq) := fun i => by
        have hgi := inv.hGen (i.cast htEq)
        rw [fsOnGroupRandOracle_decode] at hgi
        split_ifs at hgi with hlt
        have heq := Option.some.inj hgi
        dsimp only [a2]
        have hG' : s2.arrs arrGen i.val = s1.arrs arrGen i.val := congrFun hG2 i.val
        simpa only [hG', Fin.val_cast, onGroupEquiv_symm_apply] using heq
      suffices ∀ (tA : ℕ) (ht : tA = inv.t) (KA : Fin tA → ℕ) (LA : Fin tA → Fin tA → ℕ)
          (hKA : ∀ i, 0 < KA i) (aA : Fin tA → OnGroup g)
          (hrA : ∀ i, aA i ^ KA i =
            ∏ j ∈ Finset.univ.filter (fun j : Fin tA => j < i), aA j ^ LA i j),
          (∀ i, KA i = inv.K (i.cast ht)) →
          (∀ i j, LA i j = inv.L (i.cast ht) (j.cast ht)) →
          (∀ i, aA i = inv.a (i.cast ht)) →
          Function.Bijective (evalHom KA LA hKA aA hrA) by
        exact this t2 htEq K2 L2 hK2p a2 hrel2 hKeq hLeq hAeq
      intro tA ht; subst ht; intro KA LA hKA aA hrA hKe hLe hAe
      have hKf : KA = inv.K := funext hKe
      have hLf : LA = inv.L := funext fun i => funext fun j => hLe i j
      have hAf : aA = inv.a := funext hAe
      subst hKf hLf hAf; exact hbijInv
    have hinjPsi : Function.Injective (evalPsiFn g.mul s2) := by
      intro c1 c2 hc
      rw [hEvalHom c1, hEvalHom c2] at hc
      have h1 := hbij2.1 ((onGroupEquiv g).injective hc)
      have h2 := (monomialCodeEquiv K2 L2 hK2p).symm.injective h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    have hInMon : InClassGroup 𝒞 (MonomialGroup K2 L2 hK2p) := by
      have hInOnG : InClassGroup 𝒞 (OnGroup g) := by
        rw [inClassGroup_iff]
        have hc : Fintype.card (OnGroup g) = n := by
          rw [Fintype.card_congr (onGroupEquiv g), Fintype.card_fin]
        let eCard : OnGroup g ≃ Fin (Fintype.card (OnGroup g)) :=
          (onGroupEquiv g).trans (Fin.castOrderIso hc.symm).toEquiv
        refine ⟨transportCommGroup eCard, ⟨transportCommMulEquiv eCard⟩, ?_⟩
        exact h𝒞.of_mulEquiv g (transportCommGroup eCard) (transportCommMulEquiv eCard) hInG
      exact (inClassGroup_congr h𝒞
        (MulEquiv.ofBijective (evalHom K2 L2 hK2p a2 hrel2) hbij2)).mpr hInOnG
    have hSt2 : SublinearTrialState n s2 s2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hCol1 := collisionTestProg_prob_inj g.mul s2 s2 hSt2 hAcc2 hinjPsi
    have hHom1 : ∀ r3 ∈ {r : RAMState × ℕ × ℕ |
        r.1.regs regTestAcc = 1 ∧ SublinearTrialState n s2 r.1},
        (fsEval ((homLoopSublinearProg n R).compileFS n r3.1) g.mul).toOuterMeasure
          {r | ((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0} = 1 := by
      intro r3 ⟨hr3Acc, hr3St⟩
      have hProb := homLoopSublinearProg_prob g.mul R s2 r3.1 hOS2 hr3St (Or.inr hr3Acc)
      dsimp only at hProb
      simp only [hr3Acc, ↓reduceIte] at hProb
      have hAllGood : ∀ p : MonomialGroup K2 L2 hK2p × MonomialGroup K2 L2 hK2p,
          evalPsiFn g.mul s2 ((monomialCodeEquiv K2 L2 hK2p (p.1 * p.2)).cast hprod2) =
          g.mul (evalPsiFn g.mul s2 ((monomialCodeEquiv K2 L2 hK2p p.1).cast hprod2))
                (evalPsiFn g.mul s2 ((monomialCodeEquiv K2 L2 hK2p p.2).cast hprod2)) := by
        intro ⟨x, y⟩
        have hval : ∀ z : MonomialGroup K2 L2 hK2p,
            evalPsiFn g.mul s2 ((monomialCodeEquiv K2 L2 hK2p z).cast hprod2) =
              onGroupEquiv g (evalHom K2 L2 hK2p a2 hrel2 z) := fun z => by
          rw [hEvalHom]
          have hc : ((monomialCodeEquiv K2 L2 hK2p z).cast hprod2).cast hprod2.symm =
              monomialCodeEquiv K2 L2 hK2p z := Fin.ext rfl
          rw [hc, Equiv.symm_apply_apply]
        rw [hval (x * y), hval x, hval y, map_mul, onGroupEquiv_apply, onGroupEquiv_apply,
          onGroupEquiv_apply, onGroup_mul_val]
      have hp1 : ((Finset.univ.filter fun p : MonomialGroup K2 L2 hK2p × MonomialGroup K2 L2 hK2p =>
            evalPsiFn g.mul s2 ((monomialCodeEquiv K2 L2 hK2p (p.1 * p.2)).cast hprod2) =
            g.mul (evalPsiFn g.mul s2 ((monomialCodeEquiv K2 L2 hK2p p.1).cast hprod2))
                  (evalPsiFn g.mul s2 ((monomialCodeEquiv K2 L2 hK2p p.2).cast hprod2))).card :
            ENNReal) / ((n : ENNReal) ^ 2) = 1 := by
        rw [Finset.filter_true_of_mem fun p _ => hAllGood p, Finset.card_univ, Fintype.card_prod,
          card_monomialGroup, hprod2, ← sq]
        push_cast
        have hn0 : (n : ENNReal) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n))
        exact ENNReal.div_self hn0 (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))
      rw [hp1, one_pow] at hProb
      have hSub : {r : RAMState × ℕ × ℕ |
            r.1.regs regTestAcc = 1 ∧ SublinearTrialState n s2 r.1} ⊆
          {r | ((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0} := by
        intro r ⟨hr1, hrSt⟩
        have hOSr : OSValid n r.1 := sublinearTrialState_osValid hOS2 hrSt
        have hfs := (hfinSpec r.1 (fun _ => hOSr)).2.2 (by rw [hr1]; exact one_ne_zero)
        dsimp only at hfs
        change ((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0
        rw [hfs]
        exact (inClassGroup_monomialGroup_cast' hrSt.regT_eq
          (fun i => congrFun hrSt.arrK_eq i.val)
          fun i j => by
            have hidx : i.val * r.1.regs regT + j.val =
                (i.cast hrSt.regT_eq).val * t2 + (j.cast hrSt.regT_eq).val := by
              simp only [Fin.val_cast]
              exact congrArg (· + j.val) (congrArg (i.val * ·) hrSt.regT_eq)
            dsimp only [L2]; rw [hidx]; exact congrFun hrSt.arrL_eq _).mpr hInMon
      exact le_antisymm (pmf_toOuterMeasure_le_one _ _)
        (hProb.1.symm.le.trans (MeasureTheory.measure_mono hSub))
    exact le_antisymm (pmf_toOuterMeasure_le_one _ _)
      (hCol1.symm.le.trans (pmf_bind_toOuterMeasure_ge_of_set _ _ _ _ hHom1))
  have hReal := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (pmf_toOuterMeasure_le_one _ _)) h11
  have h11R : ((11 / 12 : ENNReal)).toReal = (11 / 12 : ℝ) := by
    rw [ENNReal.toReal_div]; norm_num
  rw [h11R] at hReal
  linarith

private theorem twoSidedTester_sound {n : ℕ} [NeZero n] {𝒞 : AbelianClass}
    (h𝒞 : IsIsoClosed 𝒞) {ε : ℝ} (hε : 0 < ε) (runSub : Option RAMStmt) (T : ℕ → ℕ)
    (hp : ∀ dec, runSub = some dec → dec.IsPure)
    (hfinSpec : ∀ (s : RAMState) (hOS : s.regs regTestAcc ≠ 0 → OSValid n s),
      ((finalOutProg runSub).execPure s).2 ≤ conBasisStepBound n + T n ∧
      (s.regs regTestAcc = 0 → ((finalOutProg runSub).execPure s).1.regs regOut = 0) ∧
      (∀ hacc : s.regs regTestAcc ≠ 0,
        let hV := hOS hacc
        let t := s.regs regT
        let K : Fin t → ℕ := fun i => s.arrs arrK i.val
        let L : Fin t → Fin t → ℕ := fun i j => s.arrs arrL (i.val * t + j.val)
        let hK : ∀ i, 0 < K i := fun i =>
          Nat.lt_of_lt_of_le (by decide : 0 < 2) (hV.2.1 i.val i.isLt)
        (((finalOutProg runSub).execPure s).1.regs regOut ≠ 0 ↔
          InClassGroup 𝒞 (MonomialGroup K L hK))))
    (op : Fin n → Fin n → Fin n) (hFar : IsFarFromClass 𝒞 op ε) :
    fsAcceptProb (twoSidedTester n ε runSub) op ≤ 1 / 3 := by
  set R := Nat.ceil (288 / ε)
  rw [fsAcceptProb_eq, twoSidedTester_evalForm ε runSub hp op]
  let SOut : Set (RAMState × ℕ × ℕ) :=
    {r | ((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0}
  have hAccZero_zero : ∀ u : RAMState, u.regs regTestAcc = 0 →
      (fsEval ((homLoopSublinearProg n R).compileFS n u) op).toOuterMeasure SOut = 0 := by
    intro u hu0
    have hLoop0 := homLoopSublinearProg_acc0_support op R u hu0
    rw [PMF.toOuterMeasure_apply]
    have hfn : ∀ r,
        SOut.indicator (fsEval ((homLoopSublinearProg n R).compileFS n u) op) r = 0 := by
      intro r
      by_cases hmem : r ∈ (fsEval ((homLoopSublinearProg n R).compileFS n u) op).support
      · have hr0 := hLoop0 r hmem
        have hout0 : ((finalOutProg runSub).execPure r.1).1.regs regOut = 0 :=
          (hfinSpec r.1 (fun h => absurd hr0 h)).2.1 hr0
        exact Set.indicator_of_notMem
          (fun h : ((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0 => h hout0) _
      · rw [PMF.mem_support_iff, not_not] at hmem
        simp [Set.indicator_apply, hmem]
    simp only [hfn, tsum_zero]
  have hSufLe : ∀ r1 ∈ (fsEval ((randomGeneratorsFSProg n).compileFS n
      RAMState.empty) op).support,
      let s2 := ((twoSidedPrepProg n).execDetFS op r1.1).1
      ((fsEval ((collisionTestProg n).compileFS n s2) op).bind fun r3 =>
        fsEval ((homLoopSublinearProg n R).compileFS n r3.1) op).toOuterMeasure SOut ≤
        (1 / 3 : ENNReal) := by
    intro r1 _
    dsimp only
    have hPrep := twoSidedPrepProg_execDetFS_spec op r1.1
    set s2 := ((twoSidedPrepProg n).execDetFS op r1.1).1
    rcases hPrep.1 with hAcc0 | hAcc1
    · rw [collisionTestProg_eval_acc0 op s2 hAcc0, PMF.pure_bind, hAccZero_zero s2 hAcc0]
      exact bot_le
    · have hOS2 : OSValid n s2 := (hPrep.2.2 hAcc1).1
      have hSt2 : SublinearTrialState n s2 s2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
      set t := s2.regs regT
      let K : Fin t → ℕ := fun i => s2.arrs arrK i.val
      let L : Fin t → Fin t → ℕ := fun i j => s2.arrs arrL (i.val * t + j.val)
      let hK : ∀ i, 0 < K i := fun i =>
        Nat.lt_of_lt_of_le (by decide : 0 < 2) (hOS2.2.1 i.val i.isLt)
      have hprod : ∏ i : Fin t, K i = n := hOS2.toData.2.2.1
      let Ψ : MonomialGroup K L hK → Fin n := fun x =>
        evalPsiFn op s2 ((monomialCodeEquiv K L hK x).cast hprod)
      have hColSup : ∀ r3 ∈ (fsEval ((collisionTestProg n).compileFS n s2) op).support,
          (r3.1.regs regTestAcc = 0 ∨ r3.1.regs regTestAcc = 1) ∧
          SublinearTrialState n s2 r3.1 := by
        obtain ⟨F, hFEq, hFSpec⟩ := collisionTestProg_eval_acc1 op s2 s2 hSt2 hAcc1
        intro r3 hr3
        rw [hFEq, PMF.mem_support_map_iff] at hr3
        obtain ⟨xs, _, rfl⟩ := hr3
        exact ⟨(hFSpec xs).1, (hFSpec xs).2.2⟩
      by_cases hInC : InClassGroup 𝒞 (MonomialGroup K L hK)
      · by_cases hBig : (n : ℝ) / 8 ≤ ((nonUniqueImageSet (evalPsiFn op s2)).card : ℝ)
        · have hColLe := collisionTestProg_prob_nonUnique op s2 s2 hSt2 hAcc1 hBig
          have h1 : ((fsEval ((collisionTestProg n).compileFS n s2) op).bind fun r3 =>
              fsEval ((homLoopSublinearProg n R).compileFS n r3.1) op).toOuterMeasure SOut ≤
              (fsEval ((collisionTestProg n).compileFS n s2) op).toOuterMeasure
                {r | r.1.regs regTestAcc ≠ 0} :=
            pmf_bind_toOuterMeasure_le_of_zero _ _ _ _ fun r3 _ hnot =>
              hAccZero_zero r3.1 (by simpa using hnot)
          have h63 : (1 / 6 : ENNReal) ≤ (1 / 3 : ENNReal) := by
            have : (3 : ENNReal) ≤ 6 := by norm_num
            gcongr
          exact h1.trans (hColLe.trans h63)
        · push Not at hBig
          have hNU_eq :
              (nonUniqueImageSet Ψ).card = (nonUniqueImageSet (evalPsiFn op s2)).card := by
            let e : MonomialGroup K L hK ≃ Fin n :=
              (monomialCodeEquiv K L hK).trans (Fin.castOrderIso hprod).toEquiv
            refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
            · intro x hx
              rw [nonUniqueImageSet_eq_filter] at hx ⊢
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              obtain ⟨y, hyne, hyeq⟩ := hx
              exact ⟨e y, fun h => hyne (e.injective h), hyeq⟩
            · intro _ _ _ _ h; exact e.injective h
            · intro c hc
              rw [nonUniqueImageSet_eq_filter] at hc
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
              obtain ⟨d, hdne, hdeq⟩ := hc
              refine ⟨e.symm c, ?_, e.apply_symm_apply c⟩
              rw [nonUniqueImageSet_eq_filter]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨e.symm d, fun h => hdne (e.symm.injective h), ?_⟩
              have he1 : e (e.symm c) = c := e.apply_symm_apply c
              have he2 : e (e.symm d) = d := e.apply_symm_apply d
              change evalPsiFn op s2 (e (e.symm c)) = evalPsiFn op s2 (e (e.symm d))
              rw [he1, he2]; exact hdeq
          have hcardMon : Fintype.card (MonomialGroup K L hK) = n := by
            rw [card_monomialGroup, hprod]
          have hSmall : 8 * (nonUniqueImageSet Ψ).card < Fintype.card (MonomialGroup K L hK) := by
            rw [hNU_eq, hcardMon]
            have hR : (8 * (nonUniqueImageSet (evalPsiFn op s2)).card : ℝ) < (n : ℝ) := by
              linarith
            exact_mod_cast hR
          have hDis := disagreement_card_ge_of_small_nonUnique h𝒞 op Ψ hcardMon hInC
            (le_of_lt hε) hFar hSmall
          rw [hcardMon] at hDis
          set goodSet := Finset.univ.filter fun p : MonomialGroup K L hK × MonomialGroup K L hK =>
            Ψ (p.1 * p.2) = op (Ψ p.1) (Ψ p.2)
          have hPart : goodSet.card + (disagreementSet op Ψ).card = n ^ 2 := by
            have hdisj : Disjoint goodSet (disagreementSet op Ψ) := by
              rw [Finset.disjoint_left, disagreementSet_eq_filter]
              intro p hp1 hp2
              exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
            have hunion : goodSet ∪ disagreementSet op Ψ = Finset.univ := by
              ext p; rw [disagreementSet_eq_filter]
              simp only [goodSet, Finset.mem_union, Finset.mem_filter,
                Finset.mem_univ, true_and, iff_true]; exact em _
            rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
              hcardMon, sq]
          have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
          have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hnPos
          have hGoodLe : (goodSet.card : ℝ) / ((n : ℝ) ^ 2) ≤ 1 - ε / 96 := by
            rw [div_le_iff₀ hn2]
            have hPartR : (goodSet.card : ℝ) + ((disagreementSet op Ψ).card : ℝ) = (n : ℝ) ^ 2 := by
              exact_mod_cast hPart
            linarith
          have hGoodNN : (0 : ℝ) ≤ (goodSet.card : ℝ) / ((n : ℝ) ^ 2) :=
            div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
          have hε96_le1 : ε / 96 ≤ 1 := by linarith
          have hPowR : ((goodSet.card : ℝ) / ((n : ℝ) ^ 2)) ^ R ≤ 1 / 4 := by
            refine (pow_le_pow_left₀ hGoodNN hGoodLe R).trans
              (one_sub_pow_le_one_fourth (by positivity) hε96_le1 ?_)
            have hCeil : (288 / ε : ℝ) ≤ (R : ℝ) := Nat.le_ceil (288 / ε)
            have hmul := mul_le_mul_of_nonneg_right hCeil (show (0 : ℝ) ≤ ε / 96 by positivity)
            have heq : (288 / ε : ℝ) * (ε / 96) = 3 := by field_simp; ring
            linarith
          have hPowENN :
              ((goodSet.card : ENNReal) / ((n : ENNReal) ^ 2)) ^ R ≤ (1 / 3 : ENNReal) := by
            have hleR : ((goodSet.card : ℝ) / ((n : ℝ) ^ 2)) ^ R ≤ (1 / 3 : ℝ) := by linarith
            have hOfReal := ENNReal.ofReal_le_ofReal hleR
            have hLhs : ENNReal.ofReal (((goodSet.card : ℝ) / ((n : ℝ) ^ 2)) ^ R) =
                ((goodSet.card : ENNReal) / ((n : ENNReal) ^ 2)) ^ R := by
              rw [ENNReal.ofReal_pow hGoodNN, ENNReal.ofReal_div_of_pos hn2,
                ENNReal.ofReal_natCast, ENNReal.ofReal_pow (le_of_lt hnPos),
                ENNReal.ofReal_natCast]
            have hRhs : ENNReal.ofReal (1 / 3 : ℝ) = (1 / 3 : ENNReal) := by
              rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]; norm_num
            rwa [hLhs, hRhs] at hOfReal
          refine pmf_bind_toOuterMeasure_le_const _ _ _ _ fun r3 hr3 => ?_
          obtain ⟨h301, h3St⟩ := hColSup r3 hr3
          have hProb := homLoopSublinearProg_prob op R s2 r3.1 hOS2 h3St h301
          dsimp only at hProb
          have hSub : SOut ⊆
              {r | r.1.regs regTestAcc = 1 ∧ SublinearTrialState n s2 r.1} ∪
              {r | r.1.regs regTestAcc ≠ 0 ∧
                ¬ (r.1.regs regTestAcc = 1 ∧ SublinearTrialState n s2 r.1)} := by
            intro r hr
            by_cases h0 : r.1.regs regTestAcc = 0
            · exact absurd ((hfinSpec r.1 (fun h => absurd h0 h)).2.1 h0) hr
            · by_cases hg : r.1.regs regTestAcc = 1 ∧ SublinearTrialState n s2 r.1
              · exact Or.inl hg
              · exact Or.inr ⟨h0, hg⟩
          calc (fsEval ((homLoopSublinearProg n R).compileFS n r3.1) op).toOuterMeasure SOut
              ≤ (fsEval ((homLoopSublinearProg n R).compileFS n r3.1) op).toOuterMeasure
                  ({r | r.1.regs regTestAcc = 1 ∧ SublinearTrialState n s2 r.1} ∪
                   {r | r.1.regs regTestAcc ≠ 0 ∧
                     ¬ (r.1.regs regTestAcc = 1 ∧ SublinearTrialState n s2 r.1)}) :=
                MeasureTheory.measure_mono hSub
            _ ≤ _ + _ := MeasureTheory.measure_union_le _ _
            _ = (if r3.1.regs regTestAcc = 1 then
                  ((goodSet.card : ENNReal) / ((n : ENNReal) ^ 2)) ^ R else 0) := by
                rw [hProb.1, hProb.2, add_zero]
            _ ≤ (1 / 3 : ENNReal) := by
                split_ifs
                · exact hPowENN
                · exact bot_le
      · refine pmf_bind_toOuterMeasure_le_const _ _ _ _ fun r3 hr3 => ?_
        obtain ⟨h301, h3St⟩ := hColSup r3 hr3
        have hProb := homLoopSublinearProg_prob op R s2 r3.1 hOS2 h3St h301
        dsimp only at hProb
        have hSub : SOut ⊆
            {r | r.1.regs regTestAcc ≠ 0 ∧
              ¬ (r.1.regs regTestAcc = 1 ∧ SublinearTrialState n s2 r.1)} := by
          intro r hr
          by_cases h0 : r.1.regs regTestAcc = 0
          · exact absurd ((hfinSpec r.1 (fun h => absurd h0 h)).2.1 h0) hr
          · refine ⟨h0, fun ⟨_, hrSt⟩ => ?_⟩
            have hOSr : OSValid n r.1 := sublinearTrialState_osValid hOS2 hrSt
            have hInR := ((hfinSpec r.1 (fun _ => hOSr)).2.2 h0).mp hr
            have hIn2 : InClassGroup 𝒞 (MonomialGroup K L hK) :=
              (inClassGroup_monomialGroup_cast' hrSt.regT_eq
                (fun i => congrFun hrSt.arrK_eq i.val)
                fun i j => by
                  have hidx : i.val * r.1.regs regT + j.val =
                      (i.cast hrSt.regT_eq).val * t + (j.cast hrSt.regT_eq).val := by
                    simp only [Fin.val_cast]
                    exact congrArg (· + j.val) (congrArg (i.val * ·) hrSt.regT_eq)
                  dsimp only [L]; rw [hidx]; exact congrFun hrSt.arrL_eq _).mp hInR
            exact hInC hIn2
        have hZero : (fsEval ((homLoopSublinearProg n R).compileFS n r3.1) op).toOuterMeasure SOut =
            0 := le_antisymm ((MeasureTheory.measure_mono hSub).trans hProb.2.le) bot_le
        rw [hZero]; exact bot_le
  have hAllLe : ((fsEval ((randomGeneratorsFSProg n).compileFS n RAMState.empty) op).bind fun r1 =>
      let s2 := ((twoSidedPrepProg n).execDetFS op r1.1).1
      (fsEval ((collisionTestProg n).compileFS n s2) op).bind fun r3 =>
        fsEval ((homLoopSublinearProg n R).compileFS n r3.1) op).toOuterMeasure SOut ≤
      (1 / 3 : ENNReal) :=
    pmf_bind_toOuterMeasure_le_const _ _ _ _ hSufLe
  have h13Top : (1 / 3 : ENNReal) ≠ ⊤ := by simp
  have hReal := ENNReal.toReal_mono h13Top hAllLe
  have h13R : ((1 / 3 : ENNReal)).toReal = (1 / 3 : ℝ) := by
    rw [ENNReal.toReal_div]; norm_num
  rwa [h13R] at hReal

private theorem twoSidedTester_sound_and_complete {n : ℕ} [NeZero n] {𝒞 : AbelianClass}
    (h𝒞 : IsIsoClosed 𝒞) {ε : ℝ} (hε : 0 < ε) (runSub : Option RAMStmt) (T : ℕ → ℕ)
    (hp : ∀ dec, runSub = some dec → dec.IsPure)
    (hfinSpec : ∀ (s : RAMState) (hOS : s.regs regTestAcc ≠ 0 → OSValid n s),
      ((finalOutProg runSub).execPure s).2 ≤ conBasisStepBound n + T n ∧
      (s.regs regTestAcc = 0 → ((finalOutProg runSub).execPure s).1.regs regOut = 0) ∧
      (∀ hacc : s.regs regTestAcc ≠ 0,
        let hV := hOS hacc
        let t := s.regs regT
        let K : Fin t → ℕ := fun i => s.arrs arrK i.val
        let L : Fin t → Fin t → ℕ := fun i j => s.arrs arrL (i.val * t + j.val)
        let hK : ∀ i, 0 < K i := fun i =>
          Nat.lt_of_lt_of_le (by decide : 0 < 2) (hV.2.1 i.val i.isLt)
        (((finalOutProg runSub).execPure s).1.regs regOut ≠ 0 ↔
          InClassGroup 𝒞 (MonomialGroup K L hK)))) :
    let R := Nat.ceil (288 / ε)
    IsFSTester (twoSidedTester n ε runSub) 𝒞 ε (twoSidedQueryBound n R) ∧
    ∀ res ∈ ((twoSidedTesterProg n R runSub).compileFS n RAMState.empty).support,
      res.2.1 ≤ twoSidedStepBound n R T ∧ res.2.2 ≤ twoSidedQueryBound n R := by
  set R := Nat.ceil (288 / ε)
  have hSup := twoSidedTesterProg_support_bounds (n := n) R runSub T hp
    (fun s hs => (hfinSpec s hs).1)
  have hQB : ProbOracleComp.IsQueryBounded (twoSidedTester n ε runSub)
      (twoSidedQueryBound n R) := by
    unfold twoSidedTester
    have hq := RAMStmt.compileFS_isQueryBounded_of_support (twoSidedTesterProg n R runSub)
      RAMState.empty (fun res hres => (hSup res hres).2)
    have hbind := hq.bind (m := 0)
      (fun res => OracleComp.IsCostBounded.pure (decide (res.1.regs regOut ≠ 0)) 0)
    simpa only [add_zero] using hbind
  exact ⟨⟨hQB,
    fun op hIn => twoSidedTester_complete h𝒞 ε runSub T hp hfinSpec op hIn,
    fun op hFar => twoSidedTester_sound h𝒞 hε runSub T hp hfinSpec op hFar⟩, hSup⟩

/-! ### Repaired FS-Model Headline Theorems (Intro Thms 1.1–1.2, `TestAbelianGroup`, Sec. 6) -/

/-- **Repaired FS-model Intro Theorem 1.1 & `Theorem \ref{TestAbelianGroup}`**
(`main.tex:74-76, 329-331`): There exists a two-sided FS-model tester for abelian groups
(`allAbelianClass`) making `twoSidedQueryBound n ⌈288/ε⌉ = Õ(√n + 1/ε)` Cayley-table queries and
running in `Õ(√n + 1/ε)` RAM steps on every execution path. (The literal PS-model wording in
`main.tex:74-76, 329-331` is refuted in `LowerBoundsPSRefute.lean`.) -/
theorem abelianTester_spec (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    let R := Nat.ceil (288 / ε)
    IsFSTester (twoSidedTester n ε none) allAbelianClass ε (twoSidedQueryBound n R) ∧
    ∀ res ∈ ((twoSidedTesterProg n R none).compileFS n RAMState.empty).support,
      res.2.1 ≤ twoSidedStepBound n R (fun _ => 0) ∧
      res.2.2 ≤ twoSidedQueryBound n R := by
  refine twoSidedTester_sound_and_complete isIsoClosed_allAbelianClass hε none (fun _ => 0)
    (fun _ h => nomatch h) (fun s _ => ?_)
  have hf := finalOutProg_spec_none s
  refine ⟨by rw [conBasisStepBound_eq]; omega, fun h0 => by rw [hf.1, h0], fun hacc => ?_⟩
  rw [hf.1]
  exact ⟨fun _ => inClassGroup_allAbelianClass _, fun _ => hacc⟩

/-- **Repaired FS-model Intro Theorem 1.2 & Section 6 (`main.tex:81-85, 488-494`)**: For every
isomorphism-closed subclass `𝒞` of finite abelian groups admitting a certified deterministic pure
`RAMStmt` invariant-factor decider `dec` in time `T`, `twoSidedTester n ε (some dec)` is a
two-sided FS-model tester for `𝒞` making `Õ(√n + 1/ε)` queries and running in
`Õ(√n + 1/ε) + T n` RAM steps. (The literal unpromised PS-model wording is refuted in
`LowerBoundsPSRefute.lean`; see `psPromisedSubclassTester_spec` below for the promised-abelian
PS-model tester.) -/
theorem subclassTester_spec {𝒞 : AbelianClass} (h𝒞 : IsIsoClosed 𝒞)
    {dec : RAMStmt} {T : ℕ → ℕ} (hdec : IsRAMSubclassDecider 𝒞 dec T)
    (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    let R := Nat.ceil (288 / ε)
    IsFSTester (twoSidedTester n ε (some dec)) 𝒞 ε (twoSidedQueryBound n R) ∧
    ∀ res ∈ ((twoSidedTesterProg n R (some dec)).compileFS n RAMState.empty).support,
      res.2.1 ≤ twoSidedStepBound n R T ∧
      res.2.2 ≤ twoSidedQueryBound n R :=
  twoSidedTester_sound_and_complete h𝒞 hε (some dec) T
    (fun d hd => by cases hd; exact hdec.pure)
    (fun s hs => finalOutProg_spec_some h𝒞 hdec n s hs)

/-! ### Four Concrete Two-Sided Subclass Corollaries (`main.tex:81-85, 488-494`) -/

/-- Two-sided FS-model tester for abelian groups of rank at most `k` in `Õ(√n + 1/ε)` time. -/
theorem tester_rankAtMost (k n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    let R := Nat.ceil (288 / ε)
    IsFSTester (twoSidedTester n ε (some (decideRankAtMostProg k)))
      (rankAtMostClass k) ε (twoSidedQueryBound n R) ∧
    ∀ res ∈ ((twoSidedTesterProg n R (some (decideRankAtMostProg k))).compileFS n
        RAMState.empty).support,
      res.2.1 ≤ twoSidedStepBound n R (fun _ => 5) ∧
      res.2.2 ≤ twoSidedQueryBound n R :=
  subclassTester_spec (isIsoClosed_rankAtMostClass k) (rankAtMost_ramDecider k) n hε

/-- Two-sided FS-model tester for cyclic groups in `Õ(√n + 1/ε)` time. -/
theorem tester_cyclic (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    let R := Nat.ceil (288 / ε)
    IsFSTester (twoSidedTester n ε (some decideCyclicProg))
      cyclicClass ε (twoSidedQueryBound n R) ∧
    ∀ res ∈ ((twoSidedTesterProg n R (some decideCyclicProg)).compileFS n
        RAMState.empty).support,
      res.2.1 ≤ twoSidedStepBound n R (fun _ => 5) ∧
      res.2.2 ≤ twoSidedQueryBound n R :=
  subclassTester_spec isIsoClosed_cyclicClass cyclic_ramDecider n hε

/-- Two-sided FS-model tester for abelian `p`-groups (`p` prime) in `Õ(√n + 1/ε)` time. -/
theorem tester_pGroup {p : ℕ} (hp : p.Prime) (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    let R := Nat.ceil (288 / ε)
    IsFSTester (twoSidedTester n ε (some (decidePGroupProg p)))
      (pGroupClass p) ε (twoSidedQueryBound n R) ∧
    ∀ res ∈ ((twoSidedTesterProg n R (some (decidePGroupProg p))).compileFS n
        RAMState.empty).support,
      res.2.1 ≤ twoSidedStepBound n R (fun m => 15 * (Nat.log 2 m + 2)) ∧
      res.2.2 ≤ twoSidedQueryBound n R :=
  subclassTester_spec (isIsoClosed_pGroupClass p) (pGroup_ramDecider hp) n hε

/-- Two-sided FS-model tester for vector spaces over `ℤ_p` (`p` prime) in `Õ(√n + 1/ε)` time. -/
theorem tester_vectorSpace {p : ℕ} (hp : p.Prime) (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    let R := Nat.ceil (288 / ε)
    IsFSTester (twoSidedTester n ε (some (decideVectorSpaceProg p)))
      (vectorSpaceClass p) ε (twoSidedQueryBound n R) ∧
    ∀ res ∈ ((twoSidedTesterProg n R (some (decideVectorSpaceProg p))).compileFS n
        RAMState.empty).support,
      res.2.1 ≤ twoSidedStepBound n R (fun m => 15 * (Nat.log 2 m + 1)) ∧
      res.2.2 ≤ twoSidedQueryBound n R :=
  subclassTester_spec (isIsoClosed_vectorSpaceClass p) (vectorSpace_ramDecider hp) n hε

/-! ### Promised-Abelian PS-Model Subclass Tester -/

/-- PS-model promised-abelian subclass tester: runs the size-oblivious `randomGeneratorsPS`
doubling program for up to `maxPhases` phases, then executes pure `conBasisProg` + `dec`
(`0` extra oracle queries) and outputs `decide (regOut ≠ 0)`. -/
def psPromisedSubclassTester (dec : RAMStmt) (maxPhases : ℕ) : PSTester :=
  randomGeneratorsPS.run maxPhases RAMState.empty >>= fun opt =>
    match opt with
    | none => pure false
    | some (s, _, _) =>
      (ramSeq [conBasisProg, dec]).compilePS s >>= fun res =>
        pure (decide (res.1.regs regOut ≠ 0))

/-- **Promised-Abelian PS-Model Subclass Decider**: On every finite abelian group `G` (unknown
size `|G|`), running `psPromisedSubclassTester dec (psPhaseStar |G|)` makes at most
`psCumQueryBound (psPhaseStar |G|) = Õ(√|G|)` PS-model queries, takes at most
`psCumStepBound (psPhaseStar |G|) + conBasisStepBound |G| + T |G| = Õ(√|G|) + T |G|` RAM steps on
every valid halted run, accepts with probability `≥ 2 / 3` (in fact `≥ 11 / 12`) whenever
`InClassGroup 𝒞 G`, and accepts with probability `≤ 1 / 3` (in fact `≤ 1 / 12`) whenever
`¬ InClassGroup 𝒞 G`. -/
theorem psPromisedSubclassTester_spec {𝒞 : AbelianClass} (h𝒞 : IsIsoClosed 𝒞)
    {dec : RAMStmt} {T : ℕ → ℕ} (hdec : IsRAMSubclassDecider 𝒞 dec T)
    (G : Type) [CommGroup G] [Fintype G] [Nonempty G] [DecidableEq G] :
    let maxP := psPhaseStar (Fintype.card G)
    let tester := psPromisedSubclassTester dec maxP
    ProbOracleComp.IsQueryBounded tester (psCumQueryBound maxP) ∧
    (∀ out, some out ∈ (randomGeneratorsPS.run maxP RAMState.empty).support →
      (∃ seen : List G, ∃ hnd : seen.Nodup,
          IsFullGenPSInv (psHandleOracle (G := G) (· * ·)) out.1 ⟨seen, hnd⟩) →
      out.2.1 + ((ramSeq [conBasisProg, dec]).execPure out.1).2 ≤
        psCumStepBound maxP + conBasisStepBound (Fintype.card G) + T (Fintype.card G)) ∧
    (InClassGroup 𝒞 G → 2 / 3 ≤ psAcceptProb tester (fun x y : G => x * y)) ∧
    (¬ InClassGroup 𝒞 G → psAcceptProb tester (fun x y : G => x * y) ≤ 1 / 3) := by
  intro maxP tester
  have hPostPure : (ramSeq [conBasisProg, dec]).IsPure := ⟨conBasisProg_isPure, hdec.pure⟩
  have hSpec := randomGeneratorsPS_spec (G := G)
  have hQB : ProbOracleComp.IsQueryBounded tester (psCumQueryBound maxP) := by
    unfold tester psPromisedSubclassTester
    refine (hSpec.1.bind (m := 0) fun opt => ?_).mono (by dsimp only [maxP]; omega)
    cases opt with
    | none => exact OracleComp.IsCostBounded.pure false 0
    | some out =>
      dsimp only
      rw [RAMStmt.compilePS_pure hPostPure, pure_bind]
      exact OracleComp.IsCostBounded.pure _ 0
  have hPostSpec : ∀ (s : RAMState) (seen : List G) (hnd : seen.Nodup),
      IsFullGenPSInv (psHandleOracle (G := G) (· * ·)) s ⟨seen, hnd⟩ →
      ((ramSeq [conBasisProg, dec]).execPure s).2 ≤
        conBasisStepBound (Fintype.card G) + T (Fintype.card G) ∧
      (((ramSeq [conBasisProg, dec]).execPure s).1.regs regOut ≠ 0 ↔ InClassGroup 𝒞 G) := by
    intro s seen hnd hFull
    obtain ⟨inv, _, _, _, htLog, hprod, hKL, hbij⟩ := hFull
    have hKpos : ∀ i : Fin inv.t, 0 < inv.K i := fun i => by have := inv.hK2 i; omega
    have hCB := conBasisProg_spec inv.K inv.L inv.hK2 s hKL
    dsimp only at hCB
    rw [hprod] at hCB
    set s1 := (conBasisProg.execPure s).1
    have hm2 := snfFactors_ge_two inv.K inv.L hKpos
    have hdvd := snfFactors_dvd inv.K inv.L hKpos
    have hD := hdec.spec _ (snfFactors inv.K inv.L hKpos) hm2 hdvd s1 hCB.1.1
    have hEq := snfMulEquiv inv.K inv.L hKpos
    let _ : ∀ i, NeZero (snfFactors inv.K inv.L hKpos i) := fun i => ⟨by have := hm2 i; omega⟩
    have hmProd : ∏ i, snfFactors inv.K inv.L hKpos i = Fintype.card G := by
      have hc := Fintype.card_congr hEq.toEquiv
      rw [card_monomialGroup, hprod, Fintype.card_pi] at hc
      have hcz : ∀ i, Fintype.card (Multiplicative (ZMod (snfFactors inv.K inv.L hKpos i))) =
          snfFactors inv.K inv.L hKpos i := fun i => by
        rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
      simp_rw [hcz] at hc
      exact hc.symm
    rw [hmProd] at hD
    have hStepEq : (ramSeq [conBasisProg, dec]).execPure s =
        ((dec.execPure s1).1, (conBasisProg.execPure s).2 + (dec.execPure s1).2) := by
      simp [ramSeq_cons_cons, ramSeq_singleton, s1]
    rw [hStepEq]; dsimp only
    have htPow : (inv.t + 1) ^ 4 ≤ (Nat.log 2 (Fintype.card G) + 1) ^ 4 :=
      Nat.pow_le_pow_left (by omega) 4
    have hcbLe : 3000 * (inv.t + 1) ^ 4 * (Nat.log 2 (Fintype.card G) + 3) ^ 3 ≤
        3000 * (Nat.log 2 (Fintype.card G) + 1) ^ 4 * (Nat.log 2 (Fintype.card G) + 3) ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htPow)
    refine ⟨by rw [conBasisStepBound_eq]; have := hCB.2; have := hD.2; omega, ?_⟩
    rw [hD.1]
    have hIsoG : InClassGroup 𝒞 (MonomialGroup inv.K inv.L hKpos) ↔ InClassGroup 𝒞 G :=
      inClassGroup_congr h𝒞 (MulEquiv.ofBijective (evalHom inv.K inv.L hKpos inv.a inv.hrel) hbij)
    exact (inClassGroup_congr h𝒞 hEq).symm.trans hIsoG
  let fOut : Option (RAMState × ℕ × ℕ) × List G → Bool := fun x =>
    match x.1 with
    | none => false
    | some (s, _, _) => decide (((ramSeq [conBasisProg, dec]).execPure s).1.regs regOut ≠ 0)
  have hEvalEq : psEval tester (fun x y : G => x * y) =
      (ProbOracleComp.runWith (psHandler (G := G) (fun x y : G => x * y))
        (randomGeneratorsPS.run maxP RAMState.empty) []).map fOut := by
    rw [psEval_eq]
    unfold tester psPromisedSubclassTester
    rw [ProbOracleComp.runWith_bind, PMF.map_bind, PMF.map]
    congr 1; funext ⟨opt, seen⟩
    cases opt with
    | none => simp [ProbOracleComp.runWith_pure, fOut]
    | some out =>
      dsimp only
      rw [RAMStmt.compilePS_pure hPostPure, pure_bind, ProbOracleComp.runWith_pure, PMF.map,
        PMF.pure_bind]
      rfl
  let Good : Set (Option (RAMState × ℕ × ℕ) × List G) :=
    {x | ∃ out, x.1 = some out ∧ ∃ hnd : x.2.Nodup,
      IsFullGenPSInv (psHandleOracle (G := G) (fun x y : G => x * y)) out.1 ⟨x.2, hnd⟩}
  have hTrueEq : psEval tester (fun x y : G => x * y) true =
      (ProbOracleComp.runWith (psHandler (G := G) (fun x y : G => x * y))
        (randomGeneratorsPS.run maxP RAMState.empty) []).toOuterMeasure {x | fOut x = true} := by
    rw [hEvalEq, PMF.map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun x => ?_
    by_cases h : fOut x = true
    · simp [h]
    · simp only [Set.indicator_of_notMem (show x ∉ {y | fOut y = true} from h), Ne.symm h,
        ↓reduceIte]
  refine ⟨hQB, fun out hout ⟨seen, hnd, hFull⟩ => ?_, fun hIn => ?_, fun hNotIn => ?_⟩
  · have h1 := (hSpec.2.1 out hout).1
    have h2 := (hPostSpec out.1 seen hnd hFull).1
    dsimp only [maxP] at h1 ⊢; omega
  · rw [psAcceptProb_eq, hTrueEq]
    have hSub : Good ⊆ {x | fOut x = true} := by
      rintro ⟨opt, seen⟩ ⟨out, hEq, hnd, hFull⟩
      dsimp only at hEq
      subst hEq
      have hiff := (hPostSpec out.1 seen hnd hFull).2
      simp only [Set.mem_ofPred_eq, fOut, decide_eq_true_eq]
      exact hiff.mpr hIn
    have hGe : (11 / 12 : ENNReal) ≤
        (ProbOracleComp.runWith (psHandler (G := G) (· * ·))
          (randomGeneratorsPS.run maxP RAMState.empty) []).toOuterMeasure {x | fOut x = true} :=
      hSpec.2.2.trans (MeasureTheory.measure_mono hSub)
    have hReal := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
      (pmf_toOuterMeasure_le_one _ _)) hGe
    have h11R : ((11 / 12 : ENNReal)).toReal = (11 / 12 : ℝ) := by
      rw [ENNReal.toReal_div]; norm_num
    rw [h11R] at hReal
    linarith
  · rw [psAcceptProb_eq, hTrueEq]
    have hSub : {x | fOut x = true} ⊆ Goodᶜ := by
      intro x hx hG
      obtain ⟨out, hEq, hnd, hFull⟩ := hG
      simp only [Set.mem_ofPred_eq, fOut, hEq, decide_eq_true_eq] at hx
      exact hNotIn ((hPostSpec out.1 x.2 hnd hFull).2.mp hx)
    have hCompl := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal
      (ProbOracleComp.runWith (psHandler (G := G) (· * ·))
        (randomGeneratorsPS.run maxP RAMState.empty) []) Good
    have h11 : (11 / 12 : ENNReal) + (1 / 12 : ENNReal) = 1 := by
      rw [← ENNReal.add_div, show (11 : ENNReal) + 1 = 12 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num)]
    have hBadLe : (ProbOracleComp.runWith (psHandler (G := G) (· * ·))
        (randomGeneratorsPS.run maxP RAMState.empty) []).toOuterMeasure Goodᶜ ≤
        (1 / 12 : ENNReal) := by
      have hsum : (11 / 12 : ENNReal) + (ProbOracleComp.runWith (psHandler (G := G) (· * ·))
          (randomGeneratorsPS.run maxP RAMState.empty) []).toOuterMeasure Goodᶜ ≤
          (11 / 12 : ENNReal) + (1 / 12 : ENNReal) := by
        calc _ ≤ (ProbOracleComp.runWith (psHandler (G := G) (· * ·))
              (randomGeneratorsPS.run maxP RAMState.empty) []).toOuterMeasure Good +
              (ProbOracleComp.runWith (psHandler (G := G) (· * ·))
                (randomGeneratorsPS.run maxP RAMState.empty) []).toOuterMeasure Goodᶜ :=
              add_le_add_left hSpec.2.2 _
          _ = 1 := hCompl
          _ = (11 / 12 : ENNReal) + (1 / 12 : ENNReal) := h11.symm
      exact (ENNReal.add_le_add_iff_left
        (ENNReal.div_ne_top (by norm_num) (by norm_num) : (11 / 12 : ENNReal) ≠ ⊤)).mp hsum
    have hLe : (ProbOracleComp.runWith (psHandler (G := G) (· * ·))
        (randomGeneratorsPS.run maxP RAMState.empty) []).toOuterMeasure {x | fOut x = true} ≤
        (1 / 12 : ENNReal) := (MeasureTheory.measure_mono hSub).trans hBadLe
    have hReal := ENNReal.toReal_mono (by simp : (1 / 12 : ENNReal) ≠ ⊤) hLe
    have h12R : ((1 / 12 : ENNReal)).toReal = (1 / 12 : ℝ) := by
      rw [ENNReal.toReal_div]; norm_num
    rw [h12R] at hReal
    linarith

/-- Promised-abelian PS-model tester for rank at most `k` in `Õ(√|G|)` time. -/
theorem psPromisedTester_rankAtMost (k : ℕ)
    (G : Type) [CommGroup G] [Fintype G] [Nonempty G] [DecidableEq G] :
    let maxP := psPhaseStar (Fintype.card G)
    let tester := psPromisedSubclassTester (decideRankAtMostProg k) maxP
    ProbOracleComp.IsQueryBounded tester (psCumQueryBound maxP) ∧
    (InClassGroup (rankAtMostClass k) G → 2 / 3 ≤ psAcceptProb tester (fun x y : G => x * y)) ∧
    (¬ InClassGroup (rankAtMostClass k) G →
      psAcceptProb tester (fun x y : G => x * y) ≤ 1 / 3) := by
  have h := psPromisedSubclassTester_spec (isIsoClosed_rankAtMostClass k)
    (rankAtMost_ramDecider k) G
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- Promised-abelian PS-model tester for cyclic groups in `Õ(√|G|)` time. -/
theorem psPromisedTester_cyclic
    (G : Type) [CommGroup G] [Fintype G] [Nonempty G] [DecidableEq G] :
    let maxP := psPhaseStar (Fintype.card G)
    let tester := psPromisedSubclassTester decideCyclicProg maxP
    ProbOracleComp.IsQueryBounded tester (psCumQueryBound maxP) ∧
    (InClassGroup cyclicClass G → 2 / 3 ≤ psAcceptProb tester (fun x y : G => x * y)) ∧
    (¬ InClassGroup cyclicClass G → psAcceptProb tester (fun x y : G => x * y) ≤ 1 / 3) := by
  have h := psPromisedSubclassTester_spec isIsoClosed_cyclicClass cyclic_ramDecider G
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- Promised-abelian PS-model tester for abelian `p`-groups (`p` prime) in `Õ(√|G|)` time. -/
theorem psPromisedTester_pGroup {p : ℕ} (hp : p.Prime)
    (G : Type) [CommGroup G] [Fintype G] [Nonempty G] [DecidableEq G] :
    let maxP := psPhaseStar (Fintype.card G)
    let tester := psPromisedSubclassTester (decidePGroupProg p) maxP
    ProbOracleComp.IsQueryBounded tester (psCumQueryBound maxP) ∧
    (InClassGroup (pGroupClass p) G → 2 / 3 ≤ psAcceptProb tester (fun x y : G => x * y)) ∧
    (¬ InClassGroup (pGroupClass p) G → psAcceptProb tester (fun x y : G => x * y) ≤ 1 / 3) := by
  have h := psPromisedSubclassTester_spec (isIsoClosed_pGroupClass p) (pGroup_ramDecider hp) G
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- Promised-abelian PS-model tester for `ℤ_p`-vector spaces (`p` prime) in `Õ(√|G|)` time. -/
theorem psPromisedTester_vectorSpace {p : ℕ} (hp : p.Prime)
    (G : Type) [CommGroup G] [Fintype G] [Nonempty G] [DecidableEq G] :
    let maxP := psPhaseStar (Fintype.card G)
    let tester := psPromisedSubclassTester (decideVectorSpaceProg p) maxP
    ProbOracleComp.IsQueryBounded tester (psCumQueryBound maxP) ∧
    (InClassGroup (vectorSpaceClass p) G → 2 / 3 ≤ psAcceptProb tester (fun x y : G => x * y)) ∧
    (¬ InClassGroup (vectorSpaceClass p) G →
      psAcceptProb tester (fun x y : G => x * y) ≤ 1 / 3) := by
  have h := psPromisedSubclassTester_spec (isIsoClosed_vectorSpaceClass p)
    (vectorSpace_ramDecider hp) G
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate witness on `ℤ_4` (`n = 4`, `ε = 1 / 10`): both Algorithm 1 and Algorithm 2
accept the cyclic abelian group operation on `Fin 4` with certified query bounds. -/
theorem witness_abelianTester_fin4 :
    ∃ (op : Fin 4 → Fin 4 → Fin 4),
      InClass cyclicClass op ∧
      fsAcceptProb (oneSidedTester 4 (1 / 10 : ℝ) (some decideCyclicProg)) op = 1 ∧
      2 / 3 ≤ fsAcceptProb (twoSidedTester 4 (1 / 10 : ℝ) none) op ∧
      2 / 3 ≤ fsAcceptProb (twoSidedTester 4 (1 / 10 : ℝ) (some decideCyclicProg)) op := by
  let e : Multiplicative (ZMod 4) ≃ Fin 4 :=
    Multiplicative.toAdd.trans (ZMod.finEquiv 4).symm.toEquiv
  let g4 : CommGroup (Fin 4) := transportCommGroup e
  have hCycZ4 : IsCyclic (Multiplicative (ZMod 4)) := by
    refine ⟨Multiplicative.ofAdd (1 : ZMod 4), fun x => ?_⟩
    refine ⟨(Multiplicative.toAdd x).val, ?_⟩
    apply Multiplicative.toAdd.injective
    simp
  have hInCycGrp : InClassGroup cyclicClass (OnGroup g4) :=
    inClassGroup_cyclicClass_iff.mpr
      (isCyclic_of_surjective (transportCommMulEquiv e).toMonoidHom
        (transportCommMulEquiv e).surjective)
  have hInCyc : InClass cyclicClass g4.mul := by
    rw [inClass_iff]
    obtain ⟨H, ⟨eH⟩, hH⟩ := inClassGroup_iff.mp hInCycGrp
    exact ⟨g4, fun _ _ => rfl, isIsoClosed_cyclicClass.of_mulEquiv H g4 eH.symm hH⟩
  have hInAb : InClass allAbelianClass g4.mul := by
    rw [inClass_iff]
    obtain ⟨H, ⟨eH⟩, hH⟩ := inClassGroup_iff.mp (inClassGroup_allAbelianClass (OnGroup g4))
    exact ⟨g4, fun _ _ => rfl, isIsoClosed_allAbelianClass.of_mulEquiv H g4 eH.symm hH⟩
  have h1 := (oneSidedTester_cyclic 4 (by norm_num : (0 : ℝ) < 1 / 10)).1.accept g4.mul hInCyc
  have h2 := (abelianTester_spec 4 (by norm_num : (0 : ℝ) < 1 / 10)).1.accept g4.mul hInAb
  have h3 := (tester_cyclic 4 (by norm_num : (0 : ℝ) < 1 / 10)).1.accept g4.mul hInCyc
  exact ⟨g4.mul, hInCyc, h1, h2, h3⟩

/-- Non-degenerate far-instance witness on `Fin 17` (`M = 16`, `ε = 1 / 7`): the absorbing magma
`ℤ_16 ⊔ {⋆}` is `1 / 7`-far from `allAbelianClass`, and both Algorithm 1 and Algorithm 2 accept it
with probability at most `1 / 3`. -/
theorem witness_far_absorbing_fin17 :
    ∃ (op : Fin 17 → Fin 17 → Fin 17),
      IsFarFromClass allAbelianClass op (1 / 7 : ℝ) ∧
      fsAcceptProb (oneSidedTester 17 (1 / 7 : ℝ) none) op ≤ 1 / 3 ∧
      fsAcceptProb (twoSidedTester 17 (1 / 7 : ℝ) none) op ≤ 1 / 3 := by
  let e : Multiplicative (ZMod 16) ≃ Fin 16 :=
    Multiplicative.toAdd.trans (ZMod.finEquiv 16).symm.toEquiv
  let g16 : Group (Fin 16) := (transportCommGroup e).toGroup
  have hFar := absorbingOp_far_from_class (by omega : 16 ≤ 16) g16 allAbelianClass
  have h1 := (oneSidedAbelianTester_spec 17 (by norm_num : (0 : ℝ) < 1 / 7)).1.reject _ hFar
  have h2 := (abelianTester_spec 17 (by norm_num : (0 : ℝ) < 1 / 7)).1.reject _ hFar
  exact ⟨absorbingOp g16.mul, hFar, h1, h2⟩

/-- Non-degenerate promised-abelian PS-model witness on `ℤ_2 × ℤ_2` (`|G| = 4`): accepted with
probability `≥ 2 / 3` as a `ℤ_2`-vector space and rejected (`≤ 1 / 3`) as a cyclic group. -/
theorem witness_psPromised_z2Sq :
    InClassGroup (vectorSpaceClass 2) (Multiplicative (ZMod 2 × ZMod 2)) ∧
    ¬ InClassGroup cyclicClass (Multiplicative (ZMod 2 × ZMod 2)) ∧
    2 / 3 ≤ psAcceptProb
      (psPromisedSubclassTester (decideVectorSpaceProg 2) (psPhaseStar 4))
      (fun x y : Multiplicative (ZMod 2 × ZMod 2) => x * y) ∧
    psAcceptProb
      (psPromisedSubclassTester decideCyclicProg (psPhaseStar 4))
      (fun x y : Multiplicative (ZMod 2 × ZMod 2) => x * y) ≤ 1 / 3 := by
  have hCard : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by decide
  have hsq : ∀ g : Multiplicative (ZMod 2 × ZMod 2), g ^ 2 = 1 := fun g => by
    apply Multiplicative.toAdd.injective
    rcases ha : Multiplicative.toAdd g with ⟨a, b⟩
    rw [toAdd_pow, toAdd_one, ha]
    fin_cases a <;> fin_cases b <;> decide
  have hVS : InClassGroup (vectorSpaceClass 2) (Multiplicative (ZMod 2 × ZMod 2)) :=
    (inClassGroup_vectorSpaceClass_iff 2).mpr hsq
  have hNotCyc : ¬ InClassGroup cyclicClass (Multiplicative (ZMod 2 × ZMod 2)) := by
    rw [inClassGroup_cyclicClass_iff]
    rintro ⟨g, hg⟩
    have hg2 : ∀ k : ℤ, g ^ k = 1 ∨ g ^ k = g := by
      intro k
      have hmod := Int.emod_add_mul_ediv k 2
      have hsplit : g ^ k = g ^ (k % 2) * (g ^ 2) ^ (k / 2) := by
        calc g ^ k = g ^ (k % 2 + 2 * (k / 2)) := by rw [hmod]
          _ = g ^ (k % 2) * g ^ (2 * (k / 2)) := zpow_add g _ _
          _ = g ^ (k % 2) * (g ^ 2) ^ (k / 2) := by rw [zpow_mul]; rfl
      rw [hsplit, hsq g, one_zpow, mul_one]
      have h01 : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases h01 with h0 | h1
      · left; rw [h0, zpow_zero]
      · right; rw [h1, zpow_one]
    obtain ⟨k1, hk1⟩ := hg (Multiplicative.ofAdd (1, 0))
    obtain ⟨k2, hk2⟩ := hg (Multiplicative.ofAdd (0, 1))
    rcases hg2 k1 with h | h <;> rcases hg2 k2 with h' | h' <;> simp only [h, h'] at hk1 hk2
    · exact absurd hk1 (by decide)
    · exact absurd hk1 (by decide)
    · exact absurd hk2 (by decide)
    · exact absurd (hk1.symm.trans hk2) (by decide)
  have h1 := (psPromisedTester_vectorSpace Nat.prime_two
    (Multiplicative (ZMod 2 × ZMod 2))).2.1 hVS
  have h2 := (psPromisedTester_cyclic (Multiplicative (ZMod 2 × ZMod 2))).2.2 hNotCyc
  rw [hCard] at h1 h2
  exact ⟨hVS, hNotCyc, h1, h2⟩

end Papers.arxiv_2606_23162
