module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Eli Goldin, "A Note on
   Boosting Uncloneable Encryption in Microcrypt", arXiv:2605.27647,
   https://arxiv.org/abs/2605.27647. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27647.IdenticalCopyHybrids
public import Papers.arxiv_2605_27647.SlotHybridCompiler
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Pre/Post-Query PRU Hybrids for Construction 3 (`main.tex` L729–736)

Establishes the first two PRU hybrids replacing the pre-challenge and post-challenge encryption
oracle PRU invocations `U_k` in Construction 3 (`identicalCopyScheme`) with independent
Haar-random unitaries `V ~ Haar`:

* Game 0 → Game 0.5 (`abs_idCloneProb_sub_preMid_le_negl`): replaces all `q₁` pre-challenge
  encryption oracle queries `O_id` with `O_uni` via 1-query PRU adversary `A_pre`.
* Game 0.5 → Game 1 (`abs_preMid_sub_mid_le_negl`): replaces all `q₂` post-challenge encryption
  oracle queries `O_id` with `O_uni` via 1-query PRU adversary `A_post`.

## Main definitions

* `pickMsg`, `uniEncState`, `idChalState`, `uniChalState`.
* `preMidCloneProb`, `midCloneProb`, `uniCloneProb`.

## Main results

* `abs_idCloneProb_sub_preMid_le_negl`, `abs_preMid_sub_mid_le_negl`.
* `uniChalState_eq_haarAvg`, `exists_max_hybrid_step`, `poly_piratesEvalCost_bound`.
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal Kronecker
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability QuantumEncScheme

public section

/-! ### Shared Auxiliary Lemmas -/

/-- Splitting `TwoPhaseOracleAdversary.runRounds` at round `r` inside `r + 1 + m` rounds. -/
private theorem runRounds_split_add {qIn qOut st : ℕ} (r m : ℕ)
    (step : Fin (r + 1 + m) → QProg st (qIn + st))
    (merge : Fin (r + 1 + m) → QProg (qOut + st) st)
    (O : Fin (r + 1 + m) → (Fin qIn → Bool) → QubitState qOut)
    (ρ : QubitState st) :
    TwoPhaseOracleAdversary.runRounds (r + 1 + m) step merge O ρ =
      TwoPhaseOracleAdversary.runRounds m
        (fun i => step ⟨r + 1 + i.val, by omega⟩)
        (fun i => merge ⟨r + 1 + i.val, by omega⟩)
        (fun i => O ⟨r + 1 + i.val, by omega⟩)
        ((merge ⟨r, by omega⟩).eval.applyState
          ((classicalOracleStep (stateQ := st) (O ⟨r, by omega⟩)).applyState
            ((step ⟨r, by omega⟩).eval.applyState
              (TwoPhaseOracleAdversary.runRounds r
                (fun i => step ⟨i.val, by omega⟩)
                (fun i => merge ⟨i.val, by omega⟩)
                (fun i => O ⟨i.val, by omega⟩) ρ)))) := by
  induction m with
  | zero =>
    rw [TwoPhaseOracleAdversary.runRounds_zero, TwoPhaseOracleAdversary.runRounds_succ]
    rfl
  | succ m ih =>
    erw [TwoPhaseOracleAdversary.runRounds_succ, TwoPhaseOracleAdversary.runRounds_succ]
    have hih := ih (fun i => step i.castSucc) (fun i => merge i.castSucc) (fun i => O i.castSucc)
    erw [hih]
    rfl

/-- Splitting `TwoPhaseOracleAdversary.runRounds` at an arbitrary index `r : Fin k` for a
piecewise oracle `(O_pre, O_mid, O_suf)`. -/
private theorem runRounds_split_at {qIn qOut st k : ℕ} (r : Fin k)
    (step : Fin k → QProg st (qIn + st))
    (merge : Fin k → QProg (qOut + st) st)
    (O_pre O_mid O_suf : (Fin qIn → Bool) → QubitState qOut)
    (ρ : QubitState st) :
    TwoPhaseOracleAdversary.runRounds k step merge
        (fun i m =>
          if i.val < r.val then O_pre m else if i.val = r.val then O_mid m else O_suf m) ρ =
      TwoPhaseOracleAdversary.runRounds (k - (r.val + 1))
        (fun i => step ⟨r.val + 1 + i.val, by omega⟩)
        (fun i => merge ⟨r.val + 1 + i.val, by omega⟩)
        (fun _ => O_suf)
        ((merge r).eval.applyState
          ((classicalOracleStep (stateQ := st) O_mid).applyState
            ((step r).eval.applyState
              (TwoPhaseOracleAdversary.runRounds r.val
                (fun i => step ⟨i.val, lt_trans i.isLt r.isLt⟩)
                (fun i => merge ⟨i.val, lt_trans i.isLt r.isLt⟩)
                (fun _ => O_pre) ρ)))) := by
  have hgen : ∀ (rVal m k' : ℕ) (hk : k' = rVal + 1 + m) (hr : rVal < k')
      (stP : Fin k' → QProg st (qIn + st)) (mgP : Fin k' → QProg (qOut + st) st),
      TwoPhaseOracleAdversary.runRounds k' stP mgP
          (fun i x =>
            if i.val < rVal then O_pre x else if i.val = rVal then O_mid x else O_suf x) ρ =
        TwoPhaseOracleAdversary.runRounds m
          (fun i => stP ⟨rVal + 1 + i.val, by omega⟩)
          (fun i => mgP ⟨rVal + 1 + i.val, by omega⟩)
          (fun _ => O_suf)
          ((mgP ⟨rVal, hr⟩).eval.applyState
            ((classicalOracleStep (stateQ := st) O_mid).applyState
              ((stP ⟨rVal, hr⟩).eval.applyState
                (TwoPhaseOracleAdversary.runRounds rVal
                  (fun i => stP ⟨i.val, lt_trans i.isLt hr⟩)
                  (fun i => mgP ⟨i.val, lt_trans i.isLt hr⟩)
                  (fun _ => O_pre) ρ)))) := by
    intro rVal m k' hk hr stP mgP
    subst hk
    rw [runRounds_split_add rVal m stP mgP]
    have hO1 : (fun i : Fin rVal => fun x =>
          if i.val < rVal then O_pre x else if i.val = rVal then O_mid x else O_suf x) =
        fun _ => O_pre := by funext i x; simp [i.isLt]
    have hO3 : (fun i : Fin m => fun x =>
          if rVal + 1 + i.val < rVal then O_pre x
          else if rVal + 1 + i.val = rVal then O_mid x else O_suf x) =
        fun _ => O_suf := by
      funext i x
      have h1 : ¬rVal + 1 + i.val < rVal := by omega
      have h2 : ¬rVal + 1 + i.val = rVal := by omega
      simp [h1, h2]
    simp only [hO1, hO3, lt_irrefl, ↓reduceIte]
  simpa only [Fin.eta] using hgen r.val (k - (r.val + 1)) k (by omega) r.isLt step merge

/-- Polynomial closure under constant natural powers. -/
theorem polynomiallyBounded_pow {f : ℕ → ℕ} (hf : PolynomiallyBounded f) (d : ℕ) :
    PolynomiallyBounded fun n => (f n) ^ d := by
  induction d with
  | zero => simpa using PolynomiallyBounded.const 1
  | succ d ih => simpa [pow_succ] using ih.mul hf

/-- Sum over `Fin k` of `(f i + c)` equals `(∑ i, f i) + k * c`. -/
private theorem sum_add_const_nat {k : ℕ} (f : Fin k → ℕ) (c : ℕ) :
    (∑ i : Fin k, (f i + c)) = (∑ i : Fin k, f i) + k * c := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Sum over suffix indices `{r+1, ..., k-1}` plus term `r` is at most the full sum over `Fin k`. -/
private theorem sum_suffix_add_le {k : ℕ} (r : Fin k) (f : Fin k → ℕ) :
    (∑ i : Fin (k - (r.val + 1)), f ⟨r.val + 1 + i.val, by omega⟩) + f r ≤
      ∑ i : Fin k, f i := by
  let emb : Fin (k - (r.val + 1)) → Fin k := fun i => ⟨r.val + 1 + i.val, by omega⟩
  have hinj : Function.Injective emb := fun i j hij =>
    Fin.ext (by have := congrArg Fin.val hij; dsimp only [emb] at this; omega)
  have hnotmem : r ∉ Finset.image emb Finset.univ := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi; have := congrArg Fin.val hi; dsimp only [emb] at this; omega
  have hsub : ∑ x ∈ insert r (Finset.image emb Finset.univ), f x ≤ ∑ i : Fin k, f i :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_insert hnotmem, Finset.sum_image (fun a _ b _ h => hinj h)] at hsub
  dsimp only [emb] at hsub
  omega

/-- Uniform polynomial bound on the cost upper bound of `piratesEvalProg`. -/
theorem poly_piratesEvalCost_bound {S : QuantumEncScheme} {t t' : ℕ → ℕ}
    (ht' : PolynomiallyBounded t') (adv : CloneAdversary S t t') :
    PolynomiallyBounded fun n =>
      (∑ i : Fin (t' n), (adv.pirateProg n i).cost) +
      t' n * (6 * S.ℓ_dk n + 2 * adv.regQ n + 2 * adv.pirateAdviceQ n) +
      t' n * (t' n * (adv.regQ n + adv.pirateAdviceQ n) + t' n) +
      (t' n * adv.regQ n + t' n * adv.pirateAdviceQ n) +
      3 * (t' n + 1) ^ 2 + 25 * t' n + 25 := by
  have ht'1 := ht'.add (PolynomiallyBounded.const 1)
  have h1 := adv.polyPirateCost.add (ht'.mul
    ((((PolynomiallyBounded.const 6).mul S.polyDk).add
      ((PolynomiallyBounded.const 2).mul adv.polyReg)).add
      ((PolynomiallyBounded.const 2).mul adv.polyPirateAdvice)))
  have h2 := (ht'.mul ((ht'.mul (adv.polyReg.add adv.polyPirateAdvice)).add ht')).add
    ((ht'.mul adv.polyReg).add (ht'.mul adv.polyPirateAdvice))
  have h3 := (((PolynomiallyBounded.const 3).mul (polynomiallyBounded_pow ht'1 2)).add
    ((PolynomiallyBounded.const 25).mul ht')).add (PolynomiallyBounded.const 25)
  refine ((h1.add h2).add h3).mono_of_le fun n => ?_
  dsimp only
  apply le_of_eq; ring

/-- Entrywise continuity of `applyOnRightUnitary` reindexed through `h : u = nB`. -/
theorem continuous_applyOnRightUnitary_reindex {u nA nB : ℕ} (h : u = nB)
    (ρ : QubitState (nA + nB)) (a b : Fin (nA + nB) → Bool) :
    Continuous (fun V : unitaryGroup (Fin u → Bool) ℂ =>
      ((applyOnRightUnitary nA nB (reindexUnitary h V)).applyState ρ).mat a b) := by
  subst h
  simpa only [reindexUnitary_refl] using continuous_applyOnRightUnitary_mat nA u ρ a b

/-- Entrywise continuity of `tensorPowQubits` of `applyOnRightUnitary` reindexed through `h`. -/
theorem continuous_tensorPow_applyOnRightUnitary_reindex {u t nA nB : ℕ} (h : u = nB)
    (ρ : QubitState (nA + nB)) (a b : Fin (t * (nA + nB)) → Bool) :
    Continuous (fun V : unitaryGroup (Fin u → Bool) ℂ =>
      (tensorPowQubits t ((applyOnRightUnitary nA nB (reindexUnitary h V)).applyState ρ)).mat
        a b) := by
  subst h
  simpa only [reindexUnitary_refl] using
    continuous_tensorPow_applyOnRightUnitary_mat t nA u ρ a b

/-- Reindexing the Haar variable along `reindexUnitary h` preserves `haarAvgState`. -/
private theorem haarAvgState_reindexUnitary {u b w : ℕ} (h : u = b)
    (f : unitaryGroup (Fin b → Bool) ℂ → QubitState w)
    (hf : ∀ x y, Continuous (fun W => (f W).mat x y)) :
    haarAvgState (fun V : unitaryGroup (Fin u → Bool) ℂ => f (reindexUnitary h V))
      (by subst h; simpa only [reindexUnitary_refl] using hf) =
    haarAvgState f hf := by
  subst h
  apply DensityState.ext; ext x y
  simp only [haarAvgState_mat, haarMatrixIntegral_apply, reindexUnitary_refl]

/-- Reindexing `uniformMixState` along an equivalence `e : α ≃ β`. -/
private theorem uniformMixState_congr_equiv {α β : Type} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] {w : ℕ} (e : α ≃ β)
    (f : α → QubitState w) (g : β → QubitState w) (h : ∀ a, f a = g (e a)) :
    uniformMixState f = uniformMixState g := by
  apply DensityState.ext; ext x y
  simp only [uniformMixState_mat, Matrix.smul_apply, Matrix.sum_apply, Fintype.card_congr e]
  exact Fintype.sum_equiv e _ _ fun a => by rw [h a]

/-- Total probability mass of `S.genDist n` equals `1`. -/
theorem genDist_sum_toReal_eq_one (S : QuantumEncScheme) (n : ℕ) :
    ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal = 1 := by
  have ht := (S.genDist n).tsum_coe
  rw [tsum_fintype] at ht
  have hto : (∑ p, S.genDist n p).toReal = 1 := by rw [ht]; simp
  rw [ENNReal.toReal_sum (fun p _ => PMF.apply_ne_top _ p)] at hto
  exact hto

/-- Telescoping sum identity `f K - f 0 = ∑ i : Fin K, (f (i + 1) - f i)`. -/
private theorem sum_succ_sub (f : ℕ → ℝ) (K : ℕ) :
    f K - f 0 = ∑ i : Fin K, (f (i.val + 1) - f i.val) := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith

/-- Non-uniform hybrid averaging bound: for `K > 0`, there is a triple `(p, b, r)` such that
the weighted average difference between hybrid `K` and hybrid `0` is at most `K` times the
single-step difference at `(p, b, r)`. -/
theorem exists_max_hybrid_step (S : QuantumEncScheme) (n K : ℕ) (hK : 0 < K)
    (H : ((Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool)) → Bool → ℕ → ℝ) :
    ∃ (p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool)) (b : Bool) (r : Fin K),
      |(∑ q : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n q).toReal *
          ((1 / 2 : ℝ) * H q false K + (1 / 2 : ℝ) * H q true K)) -
       (∑ q : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n q).toReal *
          ((1 / 2 : ℝ) * H q false 0 + (1 / 2 : ℝ) * H q true 0))| ≤
        (K : ℝ) * |H p b (r.val + 1) - H p b r.val| := by
  let f : (((Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool)) × Bool × Fin K) → ℝ :=
    fun x => |H x.1 x.2.1 (x.2.2.val + 1) - H x.1 x.2.1 x.2.2.val|
  have hne : (Finset.univ :
      Finset (((Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool)) × Bool × Fin K)).Nonempty :=
    ⟨((fun _ => false, fun _ => false), false, ⟨0, hK⟩), Finset.mem_univ _⟩
  obtain ⟨⟨p, b, r⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ f hne
  refine ⟨p, b, r, ?_⟩
  have habs_tele : ∀ q c, |H q c K - H q c 0| ≤
      (K : ℝ) * |H p b (r.val + 1) - H p b r.val| := fun q c => by
    rw [sum_succ_sub (H q c) K]
    calc |∑ i : Fin K, (H q c (i.val + 1) - H q c i.val)|
        ≤ ∑ i : Fin K, |H q c (i.val + 1) - H q c i.val| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin K, |H p b (r.val + 1) - H p b r.val| :=
          Finset.sum_le_sum fun i _ => hmax (q, c, i) (Finset.mem_univ _)
      _ = (K : ℝ) * |H p b (r.val + 1) - H p b r.val| := by simp
  have hdiff :
      (∑ q, (S.genDist n q).toReal * ((1 / 2 : ℝ) * H q false K + (1 / 2 : ℝ) * H q true K)) -
      (∑ q, (S.genDist n q).toReal * ((1 / 2 : ℝ) * H q false 0 + (1 / 2 : ℝ) * H q true 0)) =
      ∑ q, (S.genDist n q).toReal *
        ((1 / 2 : ℝ) * (H q false K - H q false 0) + (1 / 2 : ℝ) * (H q true K - H q true 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hdiff]
  calc |∑ q, (S.genDist n q).toReal *
          ((1 / 2 : ℝ) * (H q false K - H q false 0) +
           (1 / 2 : ℝ) * (H q true K - H q true 0))|
      ≤ ∑ q, |(S.genDist n q).toReal *
          ((1 / 2 : ℝ) * (H q false K - H q false 0) +
           (1 / 2 : ℝ) * (H q true K - H q true 0))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q, (S.genDist n q).toReal *
          ((K : ℝ) * |H p b (r.val + 1) - H p b r.val|) := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have h0 := habs_tele q false
        have h1 := habs_tele q true
        have htri := abs_add_le ((1 / 2 : ℝ) * (H q false K - H q false 0))
          ((1 / 2 : ℝ) * (H q true K - H q true 0))
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
        linarith
    _ = (∑ q, (S.genDist n q).toReal) * ((K : ℝ) * |H p b (r.val + 1) - H p b r.val|) := by
        rw [Finset.sum_mul]
    _ = (K : ℝ) * |H p b (r.val + 1) - H p b r.val| := by
        rw [genDist_sum_toReal_eq_one, one_mul]

/-- `Fintype.card (Fin n → Bool)` cast to `ℝ` equals `(2 : ℝ) ^ n`. -/
private theorem card_fin_bool_real (n : ℕ) :
    (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
  simp

/-! ### Intermediate Hybrids (Games 0, 0.5, 1, 2) -/

/-- Select message `m_0` (for `b = false`) or `m_1` (for `b = true`) from `mm`. -/
@[expose]
def pickMsg (S : QuantumEncScheme) (n : ℕ) (b : Bool)
    (mm : Fin (S.ℓ_m n + S.ℓ_m n) → Bool) : Fin (S.ℓ_m n) → Bool :=
  if b then (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2
  else (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1

/-- `pickMsg` on `false` extracts the first challenge message. -/
theorem pickMsg_false (S : QuantumEncScheme) (n : ℕ) (mm : Fin (S.ℓ_m n + S.ℓ_m n) → Bool) :
    pickMsg S n false mm = (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1 := rfl

/-- `pickMsg` on `true` extracts the second challenge message. -/
theorem pickMsg_true (S : QuantumEncScheme) (n : ℕ) (mm : Fin (S.ℓ_m n + S.ℓ_m n) → Bool) :
    pickMsg S n true mm = (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2 := rfl

/-- Ideal Haar-twirled single encryption oracle `O_uni`:
`m ↦ S.enc(ek, m) ⊗ (I / 2^{envW}) ⊗ |0^n⟩`. -/
@[expose]
noncomputable def uniEncState (S : QuantumEncScheme) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (m : Fin (S.ℓ_m n) → Bool) :
    QubitState ((S.ℓ_ct n + envW S n) + n) :=
  joinState (joinState (S.encState n ek m) (maxMixedQubits (envW S n))) (zeroState n)

/-- Real `t`-copy identical-copy challenge oracle `chal_id` for Construction 3. -/
@[expose]
noncomputable def idChalState (S : QuantumEncScheme) (U : PseudorandomUnitary)
    (hU : ∀ n, U.ℓ n = envW S n) (t : ℕ → ℕ) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (b : Bool) (mm : Fin (S.ℓ_m n + S.ℓ_m n) → Bool) :
    QubitState (t n * ((S.ℓ_ct n + envW S n) + n)) :=
  uniformMixState fun k : Fin n → Bool =>
    tensorPowQubits (t n)
      (joinState
        ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
            (reindexUnitary (hU n) (U.unitary n k))).applyState
          (purePhi S n ek (pickMsg S n b mm)))
        (zeroState n))

/-- Ideal Haar-purified `t`-copy challenge oracle `chal_uni` with catalytic `|0^n⟩` pads. -/
@[expose]
noncomputable def uniChalState (S : QuantumEncScheme) (t : ℕ → ℕ) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (b : Bool) (mm : Fin (S.ℓ_m n + S.ℓ_m n) → Bool) :
    QubitState (t n * ((S.ℓ_ct n + envW S n) + n)) :=
  (appendZerosToCopies (t n) (S.ℓ_ct n + envW S n) n).eval.applyState
    (haarPurifiedTensor (t n) (S.ℓ_ct n) (envW S n) (purePhi S n ek (pickMsg S n b mm)))

/-- Expansion of `uniChalState` as `appendZerosToCopies` applied to `haarPurifiedTensor`. -/
theorem uniChalState_apply (S : QuantumEncScheme) (t : ℕ → ℕ) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (b : Bool) (mm : Fin (S.ℓ_m n + S.ℓ_m n) → Bool) :
    uniChalState S t n ek b mm =
      (appendZerosToCopies (t n) (S.ℓ_ct n + envW S n) n).eval.applyState
        (haarPurifiedTensor (t n) (S.ℓ_ct n) (envW S n) (purePhi S n ek (pickMsg S n b mm))) := rfl

/-- `uniEncState` equals the Haar average over `V ∈ U(2^{U.ℓ n})` of `(I_A ⊗ V) Φ ⊗ |0^n⟩`. -/
private theorem uniEncState_eq_haarAvg (S : QuantumEncScheme) (U : PseudorandomUnitary)
    (hU : ∀ n, U.ℓ n = envW S n) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (m : Fin (S.ℓ_m n) → Bool) :
    uniEncState S n ek m =
      haarAvgState
        (fun V : unitaryGroup (Fin (U.ℓ n) → Bool) ℂ =>
          joinState
            ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
                (reindexUnitary (hU n) V)).applyState (purePhi S n ek m))
            (zeroState n))
        (fun a b => by
          have h := continuous_applyState_mat (QProg.appendZero (S.ℓ_ct n + envW S n) n).eval
            (fun V : unitaryGroup (Fin (U.ℓ n) → Bool) ℂ =>
              (applyOnRightUnitary (S.ℓ_ct n) (envW S n)
                (reindexUnitary (hU n) V)).applyState (purePhi S n ek m))
            (continuous_applyOnRightUnitary_reindex (hU n) (purePhi S n ek m)) a b
          simpa only [QProg.eval_appendZero_applyState] using h) := by
  have h1 : uniEncState S n ek m =
      (QProg.appendZero (S.ℓ_ct n + envW S n) n).eval.applyState
        (haarAvgState
          (fun W : unitaryGroup (Fin (envW S n) → Bool) ℂ =>
            (applyOnRightUnitary (S.ℓ_ct n) (envW S n) W).applyState (purePhi S n ek m))
          (continuous_applyOnRightUnitary_mat (S.ℓ_ct n) (envW S n) (purePhi S n ek m))) := by
    rw [haarPurifiedOne_eq, reducedLeft_purePhi, QProg.eval_appendZero_applyState, uniEncState]
  rw [h1, CPTPChannel.applyState_haarAvgState, ← haarAvgState_reindexUnitary (hU n)]
  apply DensityState.ext; ext a b
  simp only [haarAvgState_mat, haarMatrixIntegral_apply, QProg.eval_appendZero_applyState]

/-- `uniChalState` equals the Haar average over `V ∈ U(2^{U.ℓ n})` of
`((I_A ⊗ V) Φ ⊗ |0^n⟩)^{⊗ t}`. -/
theorem uniChalState_eq_haarAvg (S : QuantumEncScheme) (U : PseudorandomUnitary)
    (hU : ∀ n, U.ℓ n = envW S n) (t : ℕ → ℕ) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (b : Bool) (mm : Fin (S.ℓ_m n + S.ℓ_m n) → Bool) :
    uniChalState S t n ek b mm =
      haarAvgState
        (fun V : unitaryGroup (Fin (U.ℓ n) → Bool) ℂ =>
          tensorPowQubits (t n)
            (joinState
              ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
                  (reindexUnitary (hU n) V)).applyState (purePhi S n ek (pickMsg S n b mm)))
              (zeroState n)))
        (fun a c => by
          have h := continuous_applyState_mat
            (appendZerosToCopies (t n) (S.ℓ_ct n + envW S n) n).eval
            (fun V : unitaryGroup (Fin (U.ℓ n) → Bool) ℂ =>
              tensorPowQubits (t n)
                ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
                    (reindexUnitary (hU n) V)).applyState (purePhi S n ek (pickMsg S n b mm))))
            (continuous_tensorPow_applyOnRightUnitary_reindex (hU n)
              (purePhi S n ek (pickMsg S n b mm))) a c
          simpa only [eval_appendZerosToCopies_tensorPow] using h) := by
  rw [uniChalState, haarPurifiedTensor_eq, CPTPChannel.applyState_haarAvgState,
    ← haarAvgState_reindexUnitary (hU n)]
  apply DensityState.ext; ext a c
  simp only [haarAvgState_mat, haarMatrixIntegral_apply, eval_appendZerosToCopies_tensorPow]

/-- Game 0.5: pre-queries use `O_uni`, post-queries use `O_id`, challenge uses `chal_id`. -/
noncomputable def preMidCloneProb (S : QuantumEncScheme) (U : PseudorandomUnitary)
    (hU : ∀ n, U.ℓ n = envW S n) {t t' : ℕ → ℕ}
    (adv : CloneAdversary (identicalCopyScheme S U hU) t t') (n : ℕ) : ℝ :=
  ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
    ((1 / 2 : ℝ) * piratesWinProb adv n p.2 false
        (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
          (idChalState S U hU t n p.1 false)
          (fun _ => (identicalCopyScheme S U hU).encState n p.1)) +
     (1 / 2 : ℝ) * piratesWinProb adv n p.2 true
        (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
          (idChalState S U hU t n p.1 true)
          (fun _ => (identicalCopyScheme S U hU).encState n p.1)))

/-- Game 1: pre-queries and post-queries use `O_uni`, challenge uses `chal_id`. -/
@[expose]
noncomputable def midCloneProb (S : QuantumEncScheme) (U : PseudorandomUnitary)
    (hU : ∀ n, U.ℓ n = envW S n) {t t' : ℕ → ℕ}
    (adv : CloneAdversary (identicalCopyScheme S U hU) t t') (n : ℕ) : ℝ :=
  ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
    ((1 / 2 : ℝ) * piratesWinProb adv n p.2 false
        (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
          (idChalState S U hU t n p.1 false)
          (fun _ => uniEncState S n p.1)) +
     (1 / 2 : ℝ) * piratesWinProb adv n p.2 true
        (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
          (idChalState S U hU t n p.1 true)
          (fun _ => uniEncState S n p.1)))

/-- Game 2: pre-queries and post-queries use `O_uni`, challenge uses Haar-purified `chal_uni`. -/
@[expose]
noncomputable def uniCloneProb (S : QuantumEncScheme) (U : PseudorandomUnitary)
    (hU : ∀ n, U.ℓ n = envW S n) {t t' : ℕ → ℕ}
    (adv : CloneAdversary (identicalCopyScheme S U hU) t t') (n : ℕ) : ℝ :=
  ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
    ((1 / 2 : ℝ) * piratesWinProb adv n p.2 false
        (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
          (uniChalState S t n p.1 false)
          (fun _ => uniEncState S n p.1)) +
     (1 / 2 : ℝ) * piratesWinProb adv n p.2 true
        (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
          (uniChalState S t n p.1 true)
          (fun _ => uniEncState S n p.1)))

/-- Explicit Game 1 sum formula for `midCloneProb`. -/
theorem midCloneProb_sum (S : QuantumEncScheme) (U : PseudorandomUnitary)
    (hU : ∀ n, U.ℓ n = envW S n) {t t' : ℕ → ℕ}
    (adv : CloneAdversary (identicalCopyScheme S U hU) t t') (n : ℕ) :
    midCloneProb S U hU adv n =
      ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
        ((1 / 2 : ℝ) * piratesWinProb adv n p.2 false
            (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
              (idChalState S U hU t n p.1 false) (fun _ => uniEncState S n p.1)) +
         (1 / 2 : ℝ) * piratesWinProb adv n p.2 true
            (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
              (idChalState S U hU t n p.1 true) (fun _ => uniEncState S n p.1))) := rfl

/-- Explicit Game 2 sum formula for `uniCloneProb`. -/
theorem uniCloneProb_sum (S : QuantumEncScheme) (U : PseudorandomUnitary)
    (hU : ∀ n, U.ℓ n = envW S n) {t t' : ℕ → ℕ}
    (adv : CloneAdversary (identicalCopyScheme S U hU) t t') (n : ℕ) :
    uniCloneProb S U hU adv n =
      ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
        ((1 / 2 : ℝ) * piratesWinProb adv n p.2 false
            (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
              (uniChalState S t n p.1 false) (fun _ => uniEncState S n p.1)) +
         (1 / 2 : ℝ) * piratesWinProb adv n p.2 true
            (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
              (uniChalState S t n p.1 true) (fun _ => uniEncState S n p.1))) := rfl

/-- Explicit Game 0 expansion of `(identicalCopyScheme S U hU).idCloneProb`. -/
private theorem idCloneProb_identicalCopy_eq (S : QuantumEncScheme) (U : PseudorandomUnitary)
    (hU : ∀ n, U.ℓ n = envW S n) {t t' : ℕ → ℕ}
    (adv : CloneAdversary (identicalCopyScheme S U hU) t t') (n : ℕ) :
    (identicalCopyScheme S U hU).idCloneProb (identicalCopyPurification S U hU) adv n =
      ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
        ((1 / 2 : ℝ) * piratesWinProb adv n p.2 false
            (adv.C.runTwoPhaseSeq n (fun _ => (identicalCopyScheme S U hU).encState n p.1)
              (idChalState S U hU t n p.1 false)
              (fun _ => (identicalCopyScheme S U hU).encState n p.1)) +
         (1 / 2 : ℝ) * piratesWinProb adv n p.2 true
            (adv.C.runTwoPhaseSeq n (fun _ => (identicalCopyScheme S U hU).encState n p.1)
              (idChalState S U hU t n p.1 true)
              (fun _ => (identicalCopyScheme S U hU).encState n p.1))) := by
  erw [QuantumEncScheme.idCloneProb_eq]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [identicalCopyScheme_genDist_eq]
  congr 1
  have hchal : ∀ b : Bool,
      (fun mm : Fin (S.ℓ_m n + S.ℓ_m n) → Bool =>
        uniformMixState fun r : Fin ((identicalCopyPurification S U hU).ℓ_r n) → Bool =>
          tensorPowQubits (t n)
            ((identicalCopyPurification S U hU).pureState n p.1 (pickMsg S n b mm) r)) =
      idChalState S U hU t n p.1 b := fun b => funext fun mm => by
    dsimp only [idChalState]
    refine uniformMixState_congr_equiv
      (bitEquiv (finCongr (identicalCopyPurification_ℓ_r S U hU n))) _ _ fun r => ?_
    erw [identicalCopyPurification_pureState_eq]
    rfl
  have h0 := hchal false
  have h1 := hchal true
  dsimp only [pickMsg] at h0 h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h0
  simp only [↓reduceIte] at h1
  erw [TwoPhaseOracleAdversary.runTwoPhase_eq, TwoPhaseOracleAdversary.runTwoPhase_eq, h0, h1]

/-! ### Game 0 ↔ Game 0.5: Replacing Pre-Challenge PRU Queries via `A_pre` -/

/-- Hybrid 0 ↔ 0.5: replacing all `q₁` pre-challenge encryption oracle queries from `O_id` to
`O_uni` changes the winning probability by at most a negligible amount under PRU security. -/
theorem abs_idCloneProb_sub_preMid_le_negl (S : QuantumEncScheme)
    (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n) (hUSec : U.IsSecure)
    {t t' : ℕ → ℕ} (ht : PolynomiallyBounded t) (ht' : PolynomiallyBounded t')
    (adv : CloneAdversary (identicalCopyScheme S U hU) t t') :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n,
      |(identicalCopyScheme S U hU).idCloneProb (identicalCopyPurification S U hU) adv n -
        preMidCloneProb S U hU adv n| ≤ (ε n : ℝ) := by
  let S_id := identicalCopyScheme S U hU
  let w : ℕ → ℕ := fun n => S.ℓ_ct n + envW S n
  let advQ : ℕ → ℕ := fun n => t' n * adv.pirateAdviceQ n
  let OpreHyb : ∀ n, (Fin (S.ℓ_ek n) → Bool) → ℕ →
      Fin (adv.C.q₁ n) → (Fin (S.ℓ_m n) → Bool) → QubitState (w n + n) :=
    fun n ek r i => if i.val < r then uniEncState S n ek else S_id.encState n ek
  let H : ∀ n, ((Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool)) → Bool → ℕ → ℝ :=
    fun n p b r =>
      piratesWinProb adv n p.2 b
        (adv.C.runTwoPhaseSeq n (OpreHyb n p.1 r)
          (idChalState S U hU t n p.1 b) (fun _ => S_id.encState n p.1))
  have hchoose : ∀ n, 0 < adv.C.q₁ n →
      ∃ x : ((Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool)) × Bool × Fin (adv.C.q₁ n),
        |(∑ q, (S.genDist n q).toReal *
            ((1 / 2 : ℝ) * H n q false (adv.C.q₁ n) + (1 / 2 : ℝ) * H n q true (adv.C.q₁ n))) -
         (∑ q, (S.genDist n q).toReal *
            ((1 / 2 : ℝ) * H n q false 0 + (1 / 2 : ℝ) * H n q true 0))| ≤
          (adv.C.q₁ n : ℝ) *
            |H n x.1 x.2.1 (x.2.2.val + 1) - H n x.1 x.2.1 x.2.2.val| := fun n hq => by
    obtain ⟨p, b, r, hbd⟩ := exists_max_hybrid_step S n (adv.C.q₁ n) hq (H n)
    exact ⟨(p, b, r), hbd⟩
  let ekStar : ∀ n, 0 < adv.C.q₁ n → (Fin (S.ℓ_ek n) → Bool) :=
    fun n hq => (Classical.choose (hchoose n hq)).1.1
  let dkStar : ∀ n, 0 < adv.C.q₁ n → (Fin (S.ℓ_dk n) → Bool) :=
    fun n hq => (Classical.choose (hchoose n hq)).1.2
  let bStar : ∀ n, 0 < adv.C.q₁ n → Bool :=
    fun n hq => (Classical.choose (hchoose n hq)).2.1
  let rStar : ∀ n, 0 < adv.C.q₁ n → Fin (adv.C.q₁ n) :=
    fun n hq => (Classical.choose (hchoose n hq)).2.2
  let preFinishProg : ∀ n (hq : 0 < adv.C.q₁ n), QProg (w n + (adv.C.stateQ n + advQ n)) 1 :=
    fun n hq =>
      ((QProg.assocRL (w n) (adv.C.stateQ n) (advQ n)).comp
        ((((((((QProg.appendZero (w n) n).onLeft (adv.C.stateQ n)).comp
              (adv.C.preMerge n (rStar n hq))).comp
            (TwoPhaseOracleAdversary.compileRounds (adv.C.q₁ n - ((rStar n hq).val + 1))
              (fun i => adv.C.preStep n ⟨(rStar n hq).val + 1 + i.val, by omega⟩)
              (fun i => adv.C.preMerge n ⟨(rStar n hq).val + 1 + i.val, by omega⟩)
              (fun _ => (S_id.enc n).fixParam (ekStar n hq)))).comp
            (adv.C.preFinish n)).comp
          ((((QProg.dephase (S.ℓ_m n + S.ℓ_m n)).comp
              (idChalProg S U hU t n (ekStar n hq) (bStar n hq))).onLeft (adv.C.stateQ n)).comp
            (adv.C.postInit n))).comp
          ((TwoPhaseOracleAdversary.compileRounds (adv.C.q₂ n)
              (adv.C.postStep n) (adv.C.postMerge n)
              (fun _ => (S_id.enc n).fixParam (ekStar n hq))).comp
            (adv.C.postFinish n))).onLeft (advQ n))).comp
        (piratesEvalProg adv n (dkStar n hq) (bStar n hq))
  let A_pre : UnitaryOracleAdversary U.ℓ := {
    q := fun _ => 1
    polyQ := PolynomiallyBounded.const 1
    stateQ := fun n => w n + (adv.C.stateQ n + advQ n)
    polyState :=
      (S.polyCt.add (polyEnvW S)).add (adv.C.polyState.add (ht'.mul adv.polyPirateAdvice))
    initState := fun n =>
      if hq : 0 < adv.C.q₁ n then
        let ek := ekStar n hq
        let r := rStar n hq
        let st_r := TwoPhaseOracleAdversary.runRounds r.val
          (fun i => adv.C.preStep n ⟨i.val, lt_trans i.isLt r.isLt⟩)
          (fun i => adv.C.preMerge n ⟨i.val, lt_trans i.isLt r.isLt⟩)
          (fun _ => uniEncState S n ek) (adv.C.initState n)
        let σ_r := (QProg.assocLR (S.ℓ_m n) (adv.C.stateQ n) (advQ n)).eval.applyState
          (joinState ((adv.C.preStep n r).eval.applyState st_r)
            (foldTensorStates (t' n) (adv.pirateAdvice n)))
        (classicalOracleStep (stateQ := adv.C.stateQ n + advQ n)
          (fun m => purePhi S n ek m)).applyState σ_r
      else zeroState _
    step := fun n _ => singleBStep (S.ℓ_ct n) (envW S n) (U.ℓ n) (adv.C.stateQ n + advQ n) (hU n)
    merge := fun n _ => singleBMerge (S.ℓ_ct n) (envW S n) (U.ℓ n) (adv.C.stateQ n + advQ n) (hU n)
    finish := fun n =>
      if hq : 0 < adv.C.q₁ n then preFinishProg n hq
      else (QProg.discard (w n + (adv.C.stateQ n + advQ n))).comp (QProg.appendZero 0 1)
    polyCost := by
      have hB_st : PolynomiallyBounded fun n => adv.C.stateQ n + advQ n :=
        adv.C.polyState.add (ht'.mul adv.polyPirateAdvice)
      have hB_w : PolynomiallyBounded w := S.polyCt.add (polyEnvW S)
      have hB_encFix : PolynomiallyBounded fun n => S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost :=
        (S.polyM.add ((PolynomiallyBounded.const 5).mul S.polyEk)).add S_id.polyEnc
      have hB_idChal : PolynomiallyBounded fun n =>
          3 * S.ℓ_m n + (t n + 1) * (t n + 1) * (6 * S.ℓ_m n + 4) +
          t n * ((encPurif S n).anc + (encPurif S n).prog.cost + 5 * S.ℓ_ek n + 2 * S.ℓ_m n) +
          t n * (t n * S.ℓ_m n + t n * w n) + t n * w n + 4 * n +
          t n * ((U.applyProg n).cost + 8 * (t n + 1) * w n + 12 * n) +
          t n * (t n * (w n + (w n + n)) + n) := by
        have ht1 := ht.add (PolynomiallyBounded.const 1)
        have h1 := ((PolynomiallyBounded.const 3).mul S.polyM).add
          ((ht1.mul ht1).mul (((PolynomiallyBounded.const 6).mul S.polyM).add
            (PolynomiallyBounded.const 4)))
        have h2 := ht.mul (((polyPurifAnc S).add (polyPurifCost S)).add
          (((PolynomiallyBounded.const 5).mul S.polyEk).add
            ((PolynomiallyBounded.const 2).mul S.polyM)))
        have h3 := (ht.mul ((ht.mul S.polyM).add (ht.mul hB_w))).add
          ((ht.mul hB_w).add ((PolynomiallyBounded.const 4).mul PolynomiallyBounded.id))
        have h4 := ht.mul (U.polyCost.add
          ((((PolynomiallyBounded.const 8).mul ht1).mul hB_w).add
            ((PolynomiallyBounded.const 12).mul PolynomiallyBounded.id)))
        have h5 := ht.mul ((ht.mul (hB_w.add (hB_w.add PolynomiallyBounded.id))).add
          PolynomiallyBounded.id)
        refine ((((h1.add h2).add h3).add h4).add h5).mono_of_le fun n => ?_
        dsimp only; apply le_of_eq; ring
      have hB_pir := poly_piratesEvalCost_bound ht' adv
      have hB_tot :=
        ((((PolynomiallyBounded.const 12).mul hB_w).add
            ((PolynomiallyBounded.const 12).mul hB_st)).add
          (PolynomiallyBounded.id.add ((PolynomiallyBounded.const 2).mul S.polyM))).add
        (((adv.C.polyCost.add ((adv.C.polyQ₁.add adv.C.polyQ₂).mul (S.polyM.add hB_encFix))).add
          (hB_idChal.add hB_pir)).add (PolynomiallyBounded.const 1))
      refine hB_tot.mono_of_le fun n => ?_
      have hsb := cost_singleBStep (S.ℓ_ct n) (envW S n) (U.ℓ n) (adv.C.stateQ n + advQ n) (hU n)
      have hsm := cost_singleBMerge (S.ℓ_ct n) (envW S n) (U.ℓ n) (adv.C.stateQ n + advQ n) (hU n)
      dsimp only
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
      by_cases hq : 0 < adv.C.q₁ n
      · simp only [hq, ↓reduceDIte]
        have hfin_cost : (preFinishProg n hq).cost =
            (w n + (adv.C.stateQ n + advQ n)) +
            (((n + (adv.C.preMerge n (rStar n hq)).cost +
                ∑ i : Fin (adv.C.q₁ n - ((rStar n hq).val + 1)),
                  ((adv.C.preStep n ⟨(rStar n hq).val + 1 + i.val, by omega⟩).cost + S.ℓ_m n +
                    ((S_id.enc n).fixParam (ekStar n hq)).cost +
                    (adv.C.preMerge n ⟨(rStar n hq).val + 1 + i.val, by omega⟩).cost) +
                (adv.C.preFinish n).cost) +
              (((S.ℓ_m n + S.ℓ_m n) + (idChalProg S U hU t n (ekStar n hq) (bStar n hq)).cost) +
                (adv.C.postInit n).cost)) +
              ((∑ i : Fin (adv.C.q₂ n),
                  ((adv.C.postStep n i).cost + S.ℓ_m n +
                    ((S_id.enc n).fixParam (ekStar n hq)).cost + (adv.C.postMerge n i).cost)) +
                (adv.C.postFinish n).cost)) +
            (piratesEvalProg adv n (dkStar n hq) (bStar n hq)).cost := by
          dsimp only [preFinishProg]
          erw [QProg.cost_comp, QProg.cost_comp, QProg.cost_assocRL, QProg.cost_onLeft,
            QProg.cost_comp, QProg.cost_comp, QProg.cost_comp, QProg.cost_comp, QProg.cost_comp,
            QProg.cost_onLeft, QProg.cost_appendZero, TwoPhaseOracleAdversary.cost_compileRounds,
            QProg.cost_comp, QProg.cost_onLeft, QProg.cost_comp, QProg.cost_dephase,
            QProg.cost_comp, TwoPhaseOracleAdversary.cost_compileRounds]
          rfl
        rw [hfin_cost]
        have hfix : ((S_id.enc n).fixParam (ekStar n hq)).cost =
            S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost := by
          erw [QProg.cost_fixParam, QProg.fixParamCost_eq]; rfl
        simp_rw [hfix]
        have hic := cost_idChalProg_le S U hU t n (ekStar n hq) (bStar n hq)
        have hpi := cost_piratesEvalProg_le adv n (dkStar n hq) (bStar n hq)
        let r := rStar n hq
        have hsub : (∑ i : Fin (adv.C.q₁ n - (r.val + 1)),
              ((adv.C.preStep n ⟨r.val + 1 + i.val, by omega⟩).cost +
               (adv.C.preMerge n ⟨r.val + 1 + i.val, by omega⟩).cost)) +
            (adv.C.preMerge n r).cost ≤
            ∑ i : Fin (adv.C.q₁ n), ((adv.C.preStep n i).cost + (adv.C.preMerge n i).cost) := by
          have h1 := sum_suffix_add_le r
            (fun i => (adv.C.preStep n i).cost + (adv.C.preMerge n i).cost)
          omega
        have hsplit1 : ∑ i : Fin (adv.C.q₁ n - (r.val + 1)),
              ((adv.C.preStep n ⟨r.val + 1 + i.val, by omega⟩).cost + S.ℓ_m n +
                (S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost) +
                (adv.C.preMerge n ⟨r.val + 1 + i.val, by omega⟩).cost) ≤
            (∑ i : Fin (adv.C.q₁ n - (r.val + 1)),
              ((adv.C.preStep n ⟨r.val + 1 + i.val, by omega⟩).cost +
               (adv.C.preMerge n ⟨r.val + 1 + i.val, by omega⟩).cost)) +
            adv.C.q₁ n * (S.ℓ_m n + (S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost)) := by
          have hrew : ∑ i : Fin (adv.C.q₁ n - (r.val + 1)),
                ((adv.C.preStep n ⟨r.val + 1 + i.val, by omega⟩).cost + S.ℓ_m n +
                  (S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost) +
                  (adv.C.preMerge n ⟨r.val + 1 + i.val, by omega⟩).cost) =
              ∑ i : Fin (adv.C.q₁ n - (r.val + 1)),
                (((adv.C.preStep n ⟨r.val + 1 + i.val, by omega⟩).cost +
                  (adv.C.preMerge n ⟨r.val + 1 + i.val, by omega⟩).cost) +
                 (S.ℓ_m n + (S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost))) :=
            Finset.sum_congr rfl fun i _ => by omega
          rw [hrew, sum_add_const_nat]
          have h2 := Nat.mul_le_mul_right
            (S.ℓ_m n + (S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost))
            (Nat.sub_le (adv.C.q₁ n) (r.val + 1))
          omega
        have hsplit2 : ∑ i : Fin (adv.C.q₂ n),
              ((adv.C.postStep n i).cost + S.ℓ_m n +
                (S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost) + (adv.C.postMerge n i).cost) =
            (∑ i : Fin (adv.C.q₂ n), ((adv.C.postStep n i).cost + (adv.C.postMerge n i).cost)) +
            adv.C.q₂ n * (S.ℓ_m n + (S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost)) := by
          have hrew : ∑ i : Fin (adv.C.q₂ n),
                ((adv.C.postStep n i).cost + S.ℓ_m n +
                  (S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost) + (adv.C.postMerge n i).cost) =
              ∑ i : Fin (adv.C.q₂ n),
                (((adv.C.postStep n i).cost + (adv.C.postMerge n i).cost) +
                 (S.ℓ_m n + (S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost))) :=
            Finset.sum_congr rfl fun i _ => by omega
          rw [hrew, sum_add_const_nat]
        have hdist : (adv.C.q₁ n + adv.C.q₂ n) *
              (S.ℓ_m n + (S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost)) =
            adv.C.q₁ n * (S.ℓ_m n + (S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost)) +
            adv.C.q₂ n * (S.ℓ_m n + (S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost)) := by ring
        dsimp only [w, r] at *
        linarith
      · simp only [hq, ↓reduceDIte, QProg.cost_comp, QProg.cost_discard, QProg.cost_appendZero]
        dsimp only [w] at *
        omega
  }
  have hA_eval : ∀ (n : ℕ) (hq : 0 < adv.C.q₁ n) (V : unitaryGroup (Fin (U.ℓ n) → Bool) ℂ),
      A_pre.succProb n V =
        piratesWinProb adv n (dkStar n hq) (bStar n hq)
          (adv.C.runTwoPhaseSeq n
            (fun i m =>
              if i.val < (rStar n hq).val then uniEncState S n (ekStar n hq) m
              else if i.val = (rStar n hq).val then
                joinState
                  ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
                      (reindexUnitary (hU n) V)).applyState (purePhi S n (ekStar n hq) m))
                  (zeroState n)
              else S_id.encState n (ekStar n hq) m)
            (idChalState S U hU t n (ekStar n hq) (bStar n hq))
            (fun _ => S_id.encState n (ekStar n hq))) := by
    intro n hq V
    let ek := ekStar n hq
    let dk := dkStar n hq
    let b := bStar n hq
    let r := rStar n hq
    let OV : (Fin (S.ℓ_m n) → Bool) → QubitState (w n + n) := fun m =>
      joinState ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
        (reindexUnitary (hU n) V)).applyState (purePhi S n ek m)) (zeroState n)
    let st_r := TwoPhaseOracleAdversary.runRounds r.val
      (fun i => adv.C.preStep n ⟨i.val, lt_trans i.isLt r.isLt⟩)
      (fun i => adv.C.preMerge n ⟨i.val, lt_trans i.isLt r.isLt⟩)
      (fun _ => uniEncState S n ek) (adv.C.initState n)
    let σ_r := (QProg.assocLR (S.ℓ_m n) (adv.C.stateQ n) (advQ n)).eval.applyState
      (joinState ((adv.C.preStep n r).eval.applyState st_r)
        (foldTensorStates (t' n) (adv.pirateAdvice n)))
    have hround : UnitaryOracleAdversary.runUnitaryRounds 1 (A_pre.step n) (A_pre.merge n) V
          (A_pre.initState n) =
        (classicalOracleStep (stateQ := adv.C.stateQ n + advQ n)
          (fun m => (applyOnRightUnitary (S.ℓ_ct n) (envW S n)
            (reindexUnitary (hU n) V)).applyState (purePhi S n ek m))).applyState σ_r := by
      rw [UnitaryOracleAdversary.runUnitaryRounds_succ,
        UnitaryOracleAdversary.runUnitaryRounds_zero]
      dsimp only [A_pre]
      simp only [hq, ↓reduceDIte]
      exact eval_singleB_round_classicalOracleStep (hU n) V (fun m => purePhi S n ek m) σ_r
    have henc : ∀ m : Fin (S.ℓ_m n) → Bool,
        ((S_id.enc n).fixParam ek).eval.applyState (basisState m) = S_id.encState n ek m :=
      fun m => by
        erw [QProg.eval_fixParam_applyState, joinState_basisState, ← QuantumEncScheme.encState_eq]
    rw [UnitaryOracleAdversary.succProb_eq, UnitaryOracleAdversary.runUnitaryOracle_eq, hround]
    dsimp only [A_pre]
    simp only [hq, ↓reduceDIte]
    dsimp only [preFinishProg, σ_r]
    erw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
      classicalOracleStep_assocLR_joinState, QProg.eval_onLeft_joinState,
      QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_comp, CPTPChannel.comp_applyState,
      ← CPTPChannel.comp_applyState ((QProg.appendZero (w n) n).onLeft (adv.C.stateQ n)).eval,
      eval_onLeft_comp_classicalOracleStep]
    have hOV : (fun m => (QProg.appendZero (w n) n).eval.applyState
        ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
          (reindexUnitary (hU n) V)).applyState (purePhi S n ek m))) = OV := by
      funext m; rw [QProg.eval_appendZero_applyState]
    erw [hOV, TwoPhaseOracleAdversary.eval_compileRounds_applyState _ _ _ _ _ (fun _ => henc),
      TwoPhaseOracleAdversary.eval_compileRounds_applyState _ _ _ _ _ (fun _ => henc),
      ← runRounds_split_at r (adv.C.preStep n) (adv.C.preMerge n)
        (uniEncState S n ek) OV (S_id.encState n ek) (adv.C.initState n),
      QProg.eval_dephase_comp_onLeft_eq_classicalOracleStep (stateQ := adv.C.stateQ n)
        (idChalProg S U hU t n ek b) (idChalState S U hU t n ek b)
        (fun mm => eval_idChalProg_basisState S U hU t n ek b mm),
      eval_piratesEvalProg_measureFirstBit]
    erw [← TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]
  obtain ⟨ε₀, hε₀, hb₀⟩ := hUSec A_pre
  refine ⟨fun n => (adv.C.q₁ n : ℝ≥0) * ε₀ n, hε₀.polynomiallyBounded_mul adv.C.polyQ₁, fun n => ?_⟩
  rw [idCloneProb_identicalCopy_eq, preMidCloneProb]
  have hH0 : ∀ q c, H n q c 0 =
      piratesWinProb adv n q.2 c
        (adv.C.runTwoPhaseSeq n (fun _ => S_id.encState n q.1)
          (idChalState S U hU t n q.1 c) (fun _ => S_id.encState n q.1)) := fun q c => by
    dsimp only [H, OpreHyb]
    have hO : (fun (i : Fin (adv.C.q₁ n)) =>
        if i.val < 0 then uniEncState S n q.1 else S_id.encState n q.1) =
        fun _ => S_id.encState n q.1 := by
      funext i; simp only [Nat.not_lt_zero, ↓reduceIte]; rfl
    erw [hO]
  have hHq1 : ∀ q c, H n q c (adv.C.q₁ n) =
      piratesWinProb adv n q.2 c
        (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n q.1)
          (idChalState S U hU t n q.1 c) (fun _ => S_id.encState n q.1)) := fun q c => by
    dsimp only [H, OpreHyb]
    have hO : (fun (i : Fin (adv.C.q₁ n)) =>
        if i.val < adv.C.q₁ n then uniEncState S n q.1 else S_id.encState n q.1) =
        fun _ => uniEncState S n q.1 := by funext i; simp only [i.isLt, ↓reduceIte]
    erw [hO]
  have hsum0 : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
      ((1 / 2 : ℝ) * piratesWinProb adv n p.2 false
          (adv.C.runTwoPhaseSeq n (fun _ => S_id.encState n p.1)
            (idChalState S U hU t n p.1 false) (fun _ => S_id.encState n p.1)) +
       (1 / 2 : ℝ) * piratesWinProb adv n p.2 true
          (adv.C.runTwoPhaseSeq n (fun _ => S_id.encState n p.1)
            (idChalState S U hU t n p.1 true) (fun _ => S_id.encState n p.1)))) =
      ∑ q, (S.genDist n q).toReal * ((1 / 2 : ℝ) * H n q false 0 + (1 / 2 : ℝ) * H n q true 0) :=
    Finset.sum_congr rfl fun q _ => by rw [hH0 q false, hH0 q true]
  have hsum1 : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
      ((1 / 2 : ℝ) * piratesWinProb adv n p.2 false
          (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
            (idChalState S U hU t n p.1 false) (fun _ => S_id.encState n p.1)) +
       (1 / 2 : ℝ) * piratesWinProb adv n p.2 true
          (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
            (idChalState S U hU t n p.1 true) (fun _ => S_id.encState n p.1)))) =
      ∑ q, (S.genDist n q).toReal *
        ((1 / 2 : ℝ) * H n q false (adv.C.q₁ n) + (1 / 2 : ℝ) * H n q true (adv.C.q₁ n)) :=
    Finset.sum_congr rfl fun q _ => by rw [hHq1 q false, hHq1 q true]
  rw [hsum0, hsum1]
  by_cases hq : 0 < adv.C.q₁ n
  · have hstep_bd := Classical.choose_spec (hchoose n hq)
    let ek := ekStar n hq
    let dk := dkStar n hq
    let b := bStar n hq
    let r := rStar n hq
    have hsplit_O : ∀ (O_mid : (Fin (S.ℓ_m n) → Bool) → QubitState (w n + n)),
        adv.C.runTwoPhaseSeq n
          (fun i m =>
            if i.val < r.val then uniEncState S n ek m
            else if i.val = r.val then O_mid m
            else S_id.encState n ek m)
          (idChalState S U hU t n ek b) (fun _ => S_id.encState n ek) =
        (adv.C.postFinish n).eval.applyState
          (TwoPhaseOracleAdversary.runRounds (adv.C.q₂ n) (adv.C.postStep n) (adv.C.postMerge n)
            (fun _ => S_id.encState n ek)
            ((adv.C.postInit n).eval.applyState
              ((classicalOracleStep (stateQ := adv.C.stateQ n)
                  (idChalState S U hU t n ek b)).applyState
                ((adv.C.preFinish n).eval.applyState
                  (TwoPhaseOracleAdversary.runRounds (adv.C.q₁ n - (r.val + 1))
                    (fun i => adv.C.preStep n ⟨r.val + 1 + i.val, by omega⟩)
                    (fun i => adv.C.preMerge n ⟨r.val + 1 + i.val, by omega⟩)
                    (fun _ => S_id.encState n ek)
                    ((adv.C.preMerge n r).eval.applyState
                      ((classicalOracleStep (stateQ := adv.C.stateQ n) O_mid).applyState
                        ((adv.C.preStep n r).eval.applyState
                          (TwoPhaseOracleAdversary.runRounds r.val
                            (fun i => adv.C.preStep n ⟨i.val, lt_trans i.isLt r.isLt⟩)
                            (fun i => adv.C.preMerge n ⟨i.val, lt_trans i.isLt r.isLt⟩)
                            (fun _ => uniEncState S n ek) (adv.C.initState n)))))))))) := by
      intro O_mid
      erw [TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]
      congr 5
      exact runRounds_split_at r (adv.C.preStep n) (adv.C.preMerge n)
        (uniEncState S n ek) O_mid (S_id.encState n ek) (adv.C.initState n)
    have hHaar_eq : haarIntegral (A_pre.succProb n) = H n (ek, dk) b (r.val + 1) := by
      have hOr_succ : OpreHyb n ek (r.val + 1) =
          (fun i m =>
            if i.val < r.val then uniEncState S n ek m
            else if i.val = r.val then uniEncState S n ek m
            else S_id.encState n ek m) := by
        funext i m; dsimp only [OpreHyb]
        by_cases h1 : i.val < r.val
        · have h2 : i.val < r.val + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
        · by_cases h2 : i.val = r.val
          · have h3 : i.val < r.val + 1 := by omega
            simp only [h1, h3, ↓reduceIte]
            simp only [h2, ↓reduceIte]
          · have h3 : ¬ i.val < r.val + 1 := by omega
            simp only [h1, h2, h3, ↓reduceIte]; rfl
      have hH_rew : H n (ek, dk) b (r.val + 1) =
          piratesWinProb adv n dk b
            (adv.C.runTwoPhaseSeq n
              (fun i m =>
                if i.val < r.val then uniEncState S n ek m
                else if i.val = r.val then uniEncState S n ek m
                else S_id.encState n ek m)
              (idChalState S U hU t n ek b) (fun _ => S_id.encState n ek)) := by
        dsimp only [H]; erw [hOr_succ]; rfl
      rw [hH_rew, hsplit_O (uniEncState S n ek)]
      let OVfn : unitaryGroup (Fin (U.ℓ n) → Bool) ℂ →
          (Fin (S.ℓ_m n) → Bool) → QubitState (w n + n) := fun V m =>
        joinState ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
          (reindexUnitary (hU n) V)).applyState (purePhi S n ek m)) (zeroState n)
      have hOV_cont : ∀ m a c, Continuous (fun V => (OVfn V m).mat a c) := fun m a c => by
        have h := continuous_applyState_mat (QProg.appendZero (S.ℓ_ct n + envW S n) n).eval
          (fun V : unitaryGroup (Fin (U.ℓ n) → Bool) ℂ =>
            (applyOnRightUnitary (S.ℓ_ct n) (envW S n)
              (reindexUnitary (hU n) V)).applyState (purePhi S n ek m))
          (continuous_applyOnRightUnitary_reindex (hU n) (purePhi S n ek m)) a c
        simpa only [OVfn, QProg.eval_appendZero_applyState] using h
      have hmid_eq : ∀ σ : QubitState (S.ℓ_m n + adv.C.stateQ n),
          (classicalOracleStep (stateQ := adv.C.stateQ n) (uniEncState S n ek)).applyState σ =
          haarAvgState
            (fun V => (classicalOracleStep (stateQ := adv.C.stateQ n) (OVfn V)).applyState σ)
            (continuous_classicalOracleStep_mat OVfn hOV_cont σ) := fun σ => by
        have huni_fn : uniEncState S n ek =
            fun m => haarAvgState (fun V => OVfn V m) (hOV_cont m) :=
          funext fun m => uniEncState_eq_haarAvg S U hU n ek m
        rw [huni_fn]
        exact classicalOracleStep_haarAvgState OVfn hOV_cont σ
      erw [hmid_eq, CPTPChannel.applyState_haarAvgState, runRounds_haarAvgState,
        CPTPChannel.applyState_haarAvgState, CPTPChannel.applyState_haarAvgState,
        CPTPChannel.applyState_haarAvgState, runRounds_haarAvgState,
        CPTPChannel.applyState_haarAvgState, piratesWinProb_haarAvgState]
      congr 1; funext V
      erw [hA_eval n hq V, hsplit_O]; rfl
    have hPRU_eq : (∑ k : Fin n → Bool, A_pre.succProb n (U.unitary n k)) / (2 : ℝ) ^ n =
        H n (ek, dk) b r.val := by
      have hOr_r : OpreHyb n ek r.val =
          (fun i m =>
            if i.val < r.val then uniEncState S n ek m
            else if i.val = r.val then S_id.encState n ek m
            else S_id.encState n ek m) := by
        funext i m; dsimp only [OpreHyb]
        by_cases h1 : i.val < r.val
        · simp only [h1, ↓reduceIte]
        · by_cases h2 : i.val = r.val
          · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; rfl
          · simp only [h1, h2, ↓reduceIte]; rfl
      have hH_rew : H n (ek, dk) b r.val =
          piratesWinProb adv n dk b
            (adv.C.runTwoPhaseSeq n
              (fun i m =>
                if i.val < r.val then uniEncState S n ek m
                else if i.val = r.val then S_id.encState n ek m
                else S_id.encState n ek m)
              (idChalState S U hU t n ek b) (fun _ => S_id.encState n ek)) := by
        dsimp only [H]; erw [hOr_r]; rfl
      rw [hH_rew, hsplit_O (S_id.encState n ek)]
      let OKfn : (Fin n → Bool) → (Fin (S.ℓ_m n) → Bool) → QubitState (w n + n) := fun k m =>
        joinState ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
          (reindexUnitary (hU n) (U.unitary n k))).applyState (purePhi S n ek m)) (zeroState n)
      have hmid_eq : ∀ σ : QubitState (S.ℓ_m n + adv.C.stateQ n),
          (classicalOracleStep (stateQ := adv.C.stateQ n) (S_id.encState n ek)).applyState σ =
          uniformMixState
            (fun k => (classicalOracleStep (stateQ := adv.C.stateQ n) (OKfn k)).applyState σ) :=
        fun σ => by
          have hid_fn : S_id.encState n ek = fun m => uniformMixState (fun k => OKfn k m) :=
            funext fun m => identicalCopyScheme_encState_eq S U hU n ek m
          rw [hid_fn]
          exact classicalOracleStep_uniformMixState OKfn σ
      erw [hmid_eq, CPTPChannel.applyState_uniformMixState, runRounds_uniformMixState,
        CPTPChannel.applyState_uniformMixState, CPTPChannel.applyState_uniformMixState,
        CPTPChannel.applyState_uniformMixState, runRounds_uniformMixState,
        CPTPChannel.applyState_uniformMixState, piratesWinProb_uniformMixState]
      rw [card_fin_bool_real]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      erw [hA_eval n hq (U.unitary n k), hsplit_O]; rfl
    have hstep : |H n (ek, dk) b (r.val + 1) - H n (ek, dk) b r.val| ≤ (ε₀ n : ℝ) := by
      rw [← hHaar_eq, ← hPRU_eq]
      exact hb₀ n
    rw [abs_sub_comm]
    calc |(∑ q, (S.genDist n q).toReal *
            ((1 / 2 : ℝ) * H n q false (adv.C.q₁ n) + (1 / 2 : ℝ) * H n q true (adv.C.q₁ n))) -
          (∑ q, (S.genDist n q).toReal *
            ((1 / 2 : ℝ) * H n q false 0 + (1 / 2 : ℝ) * H n q true 0))|
        ≤ (adv.C.q₁ n : ℝ) * |H n (ek, dk) b (r.val + 1) - H n (ek, dk) b r.val| := hstep_bd
      _ ≤ (adv.C.q₁ n : ℝ) * (ε₀ n : ℝ) := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (((adv.C.q₁ n : ℝ≥0) * ε₀ n : ℝ≥0) : ℝ) := by push_cast; rfl
  · have hq0 : adv.C.q₁ n = 0 := by omega
    rw [hq0, sub_self, abs_zero]
    exact NNReal.coe_nonneg _

/-! ### Game 0.5 ↔ Game 1: Replacing Post-Challenge PRU Queries via `A_post` -/

/-- Hybrid 0.5 ↔ 1: replacing all `q₂` post-challenge encryption oracle queries from `O_id` to
`O_uni` changes the winning probability by at most a negligible amount under PRU security. -/
theorem abs_preMid_sub_mid_le_negl (S : QuantumEncScheme)
    (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n) (hUSec : U.IsSecure)
    {t t' : ℕ → ℕ} (ht' : PolynomiallyBounded t')
    (adv : CloneAdversary (identicalCopyScheme S U hU) t t') :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n,
      |preMidCloneProb S U hU adv n - midCloneProb S U hU adv n| ≤ (ε n : ℝ) := by
  let S_id := identicalCopyScheme S U hU
  let w : ℕ → ℕ := fun n => S.ℓ_ct n + envW S n
  let advQ : ℕ → ℕ := fun n => t' n * adv.pirateAdviceQ n
  let OpostHyb : ∀ n, (Fin (S.ℓ_ek n) → Bool) → ℕ →
      Fin (adv.C.q₂ n) → (Fin (S.ℓ_m n) → Bool) → QubitState (w n + n) :=
    fun n ek r i => if i.val < r then uniEncState S n ek else S_id.encState n ek
  let H : ∀ n, ((Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool)) → Bool → ℕ → ℝ :=
    fun n p b r =>
      piratesWinProb adv n p.2 b
        (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
          (idChalState S U hU t n p.1 b) (OpostHyb n p.1 r))
  have hchoose : ∀ n, 0 < adv.C.q₂ n →
      ∃ x : ((Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool)) × Bool × Fin (adv.C.q₂ n),
        |(∑ q, (S.genDist n q).toReal *
            ((1 / 2 : ℝ) * H n q false (adv.C.q₂ n) + (1 / 2 : ℝ) * H n q true (adv.C.q₂ n))) -
         (∑ q, (S.genDist n q).toReal *
            ((1 / 2 : ℝ) * H n q false 0 + (1 / 2 : ℝ) * H n q true 0))| ≤
          (adv.C.q₂ n : ℝ) *
            |H n x.1 x.2.1 (x.2.2.val + 1) - H n x.1 x.2.1 x.2.2.val| := fun n hq => by
    obtain ⟨p, b, r, hbd⟩ := exists_max_hybrid_step S n (adv.C.q₂ n) hq (H n)
    exact ⟨(p, b, r), hbd⟩
  let ekStar : ∀ n, 0 < adv.C.q₂ n → (Fin (S.ℓ_ek n) → Bool) :=
    fun n hq => (Classical.choose (hchoose n hq)).1.1
  let dkStar : ∀ n, 0 < adv.C.q₂ n → (Fin (S.ℓ_dk n) → Bool) :=
    fun n hq => (Classical.choose (hchoose n hq)).1.2
  let bStar : ∀ n, 0 < adv.C.q₂ n → Bool :=
    fun n hq => (Classical.choose (hchoose n hq)).2.1
  let rStar : ∀ n, 0 < adv.C.q₂ n → Fin (adv.C.q₂ n) :=
    fun n hq => (Classical.choose (hchoose n hq)).2.2
  let postFinishProg : ∀ n (hq : 0 < adv.C.q₂ n), QProg (w n + (adv.C.stateQ n + advQ n)) 1 :=
    fun n hq =>
      ((QProg.assocRL (w n) (adv.C.stateQ n) (advQ n)).comp
        ((((((QProg.appendZero (w n) n).onLeft (adv.C.stateQ n)).comp
            (adv.C.postMerge n (rStar n hq))).comp
          (TwoPhaseOracleAdversary.compileRounds (adv.C.q₂ n - ((rStar n hq).val + 1))
            (fun i => adv.C.postStep n ⟨(rStar n hq).val + 1 + i.val, by omega⟩)
            (fun i => adv.C.postMerge n ⟨(rStar n hq).val + 1 + i.val, by omega⟩)
            (fun _ => (S_id.enc n).fixParam (ekStar n hq)))).comp
          (adv.C.postFinish n)).onLeft (advQ n))).comp
        (piratesEvalProg adv n (dkStar n hq) (bStar n hq))
  let A_post : UnitaryOracleAdversary U.ℓ := {
    q := fun _ => 1
    polyQ := PolynomiallyBounded.const 1
    stateQ := fun n => w n + (adv.C.stateQ n + advQ n)
    polyState :=
      (S.polyCt.add (polyEnvW S)).add (adv.C.polyState.add (ht'.mul adv.polyPirateAdvice))
    initState := fun n =>
      if hq : 0 < adv.C.q₂ n then
        let ek := ekStar n hq
        let b := bStar n hq
        let r := rStar n hq
        let st₁ := TwoPhaseOracleAdversary.runRounds (adv.C.q₁ n)
          (adv.C.preStep n) (adv.C.preMerge n) (fun _ => uniEncState S n ek) (adv.C.initState n)
        let st_chal := (adv.C.postInit n).eval.applyState
          ((classicalOracleStep (stateQ := adv.C.stateQ n)
            (idChalState S U hU t n ek b)).applyState ((adv.C.preFinish n).eval.applyState st₁))
        let st_r := TwoPhaseOracleAdversary.runRounds r.val
          (fun i => adv.C.postStep n ⟨i.val, lt_trans i.isLt r.isLt⟩)
          (fun i => adv.C.postMerge n ⟨i.val, lt_trans i.isLt r.isLt⟩)
          (fun _ => uniEncState S n ek) st_chal
        let σ_r := (QProg.assocLR (S.ℓ_m n) (adv.C.stateQ n) (advQ n)).eval.applyState
          (joinState ((adv.C.postStep n r).eval.applyState st_r)
            (foldTensorStates (t' n) (adv.pirateAdvice n)))
        (classicalOracleStep (stateQ := adv.C.stateQ n + advQ n)
          (fun m => purePhi S n ek m)).applyState σ_r
      else zeroState _
    step := fun n _ => singleBStep (S.ℓ_ct n) (envW S n) (U.ℓ n) (adv.C.stateQ n + advQ n) (hU n)
    merge := fun n _ => singleBMerge (S.ℓ_ct n) (envW S n) (U.ℓ n) (adv.C.stateQ n + advQ n) (hU n)
    finish := fun n =>
      if hq : 0 < adv.C.q₂ n then postFinishProg n hq
      else (QProg.discard (w n + (adv.C.stateQ n + advQ n))).comp (QProg.appendZero 0 1)
    polyCost := by
      have hB_st : PolynomiallyBounded fun n => adv.C.stateQ n + advQ n :=
        adv.C.polyState.add (ht'.mul adv.polyPirateAdvice)
      have hB_w : PolynomiallyBounded w := S.polyCt.add (polyEnvW S)
      have hB_encFix : PolynomiallyBounded fun n => S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost :=
        (S.polyM.add ((PolynomiallyBounded.const 5).mul S.polyEk)).add S_id.polyEnc
      have hB_pir := poly_piratesEvalCost_bound ht' adv
      have hB_tot :=
        ((((PolynomiallyBounded.const 12).mul hB_w).add
            ((PolynomiallyBounded.const 12).mul hB_st)).add PolynomiallyBounded.id).add
        (((adv.C.polyCost.add (adv.C.polyQ₂.mul (S.polyM.add hB_encFix))).add hB_pir).add
          (PolynomiallyBounded.const 1))
      refine hB_tot.mono_of_le fun n => ?_
      have hsb := cost_singleBStep (S.ℓ_ct n) (envW S n) (U.ℓ n) (adv.C.stateQ n + advQ n) (hU n)
      have hsm := cost_singleBMerge (S.ℓ_ct n) (envW S n) (U.ℓ n) (adv.C.stateQ n + advQ n) (hU n)
      dsimp only
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
      by_cases hq : 0 < adv.C.q₂ n
      · simp only [hq, ↓reduceDIte]
        have hfin_cost : (postFinishProg n hq).cost =
            (w n + (adv.C.stateQ n + advQ n)) +
            (((n + (adv.C.postMerge n (rStar n hq)).cost) +
              ∑ i : Fin (adv.C.q₂ n - ((rStar n hq).val + 1)),
                ((adv.C.postStep n ⟨(rStar n hq).val + 1 + i.val, by omega⟩).cost + S.ℓ_m n +
                  ((S_id.enc n).fixParam (ekStar n hq)).cost +
                  (adv.C.postMerge n ⟨(rStar n hq).val + 1 + i.val, by omega⟩).cost)) +
              (adv.C.postFinish n).cost) +
            (piratesEvalProg adv n (dkStar n hq) (bStar n hq)).cost := by
          dsimp only [postFinishProg]
          erw [QProg.cost_comp, QProg.cost_comp, QProg.cost_assocRL, QProg.cost_onLeft,
            QProg.cost_comp, QProg.cost_comp, QProg.cost_comp, QProg.cost_onLeft,
            QProg.cost_appendZero, TwoPhaseOracleAdversary.cost_compileRounds]
          rfl
        rw [hfin_cost]
        have hfix : ((S_id.enc n).fixParam (ekStar n hq)).cost =
            S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost := by
          erw [QProg.cost_fixParam, QProg.fixParamCost_eq]; rfl
        simp_rw [hfix]
        have hpi := cost_piratesEvalProg_le adv n (dkStar n hq) (bStar n hq)
        let r := rStar n hq
        have hsub : (∑ i : Fin (adv.C.q₂ n - (r.val + 1)),
              ((adv.C.postStep n ⟨r.val + 1 + i.val, by omega⟩).cost +
               (adv.C.postMerge n ⟨r.val + 1 + i.val, by omega⟩).cost)) +
            (adv.C.postMerge n r).cost ≤
            ∑ i : Fin (adv.C.q₂ n), ((adv.C.postStep n i).cost + (adv.C.postMerge n i).cost) := by
          have h1 := sum_suffix_add_le r
            (fun i => (adv.C.postStep n i).cost + (adv.C.postMerge n i).cost)
          omega
        have hsplit1 : ∑ i : Fin (adv.C.q₂ n - (r.val + 1)),
              ((adv.C.postStep n ⟨r.val + 1 + i.val, by omega⟩).cost + S.ℓ_m n +
                (S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost) +
                (adv.C.postMerge n ⟨r.val + 1 + i.val, by omega⟩).cost) ≤
            (∑ i : Fin (adv.C.q₂ n - (r.val + 1)),
              ((adv.C.postStep n ⟨r.val + 1 + i.val, by omega⟩).cost +
               (adv.C.postMerge n ⟨r.val + 1 + i.val, by omega⟩).cost)) +
            adv.C.q₂ n * (S.ℓ_m n + (S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost)) := by
          have hrew : ∑ i : Fin (adv.C.q₂ n - (r.val + 1)),
                ((adv.C.postStep n ⟨r.val + 1 + i.val, by omega⟩).cost + S.ℓ_m n +
                  (S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost) +
                  (adv.C.postMerge n ⟨r.val + 1 + i.val, by omega⟩).cost) =
              ∑ i : Fin (adv.C.q₂ n - (r.val + 1)),
                (((adv.C.postStep n ⟨r.val + 1 + i.val, by omega⟩).cost +
                  (adv.C.postMerge n ⟨r.val + 1 + i.val, by omega⟩).cost) +
                 (S.ℓ_m n + (S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost))) :=
            Finset.sum_congr rfl fun i _ => by omega
          rw [hrew, sum_add_const_nat]
          have h2 := Nat.mul_le_mul_right
            (S.ℓ_m n + (S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost))
            (Nat.sub_le (adv.C.q₂ n) (r.val + 1))
          omega
        have h1 :
            (singleBStep (S.ℓ_ct n) (envW S n) (U.ℓ n) (adv.C.stateQ n + advQ n) (hU n)).cost +
            (singleBMerge (S.ℓ_ct n) (envW S n) (U.ℓ n) (adv.C.stateQ n + advQ n) (hU n)).cost +
            (S.ℓ_ct n + envW S n + (adv.C.stateQ n + advQ n)) ≤
            12 * (S.ℓ_ct n + envW S n) + 12 * (adv.C.stateQ n + advQ n) := by omega
        have h2 : (adv.C.postMerge n (rStar n hq)).cost +
            (∑ i : Fin (adv.C.q₂ n - ((rStar n hq).val + 1)),
              ((adv.C.postStep n ⟨(rStar n hq).val + 1 + i.val, by omega⟩).cost + S.ℓ_m n +
                (S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost) +
                (adv.C.postMerge n ⟨(rStar n hq).val + 1 + i.val, by omega⟩).cost)) ≤
            (∑ j : Fin (adv.C.q₂ n), ((adv.C.postStep n j).cost + (adv.C.postMerge n j).cost)) +
            adv.C.q₂ n * (S.ℓ_m n + (S.ℓ_m n + 5 * S.ℓ_ek n + (S_id.enc n).cost)) := by
          dsimp only [r] at hsub hsplit1
          omega
        dsimp only [w] at *
        omega
      · simp only [hq, ↓reduceDIte, QProg.cost_comp, QProg.cost_discard, QProg.cost_appendZero]
        dsimp only [w] at *
        omega
  }
  have hA_eval : ∀ (n : ℕ) (hq : 0 < adv.C.q₂ n) (V : unitaryGroup (Fin (U.ℓ n) → Bool) ℂ),
      A_post.succProb n V =
        piratesWinProb adv n (dkStar n hq) (bStar n hq)
          (adv.C.runTwoPhaseSeq n
            (fun _ => uniEncState S n (ekStar n hq))
            (idChalState S U hU t n (ekStar n hq) (bStar n hq))
            (fun i m =>
              if i.val < (rStar n hq).val then uniEncState S n (ekStar n hq) m
              else if i.val = (rStar n hq).val then
                joinState
                  ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
                      (reindexUnitary (hU n) V)).applyState (purePhi S n (ekStar n hq) m))
                  (zeroState n)
              else S_id.encState n (ekStar n hq) m)) := by
    intro n hq V
    let ek := ekStar n hq
    let dk := dkStar n hq
    let b := bStar n hq
    let r := rStar n hq
    let OV : (Fin (S.ℓ_m n) → Bool) → QubitState (w n + n) := fun m =>
      joinState ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
        (reindexUnitary (hU n) V)).applyState (purePhi S n ek m)) (zeroState n)
    let st₁ := TwoPhaseOracleAdversary.runRounds (adv.C.q₁ n)
      (adv.C.preStep n) (adv.C.preMerge n) (fun _ => uniEncState S n ek) (adv.C.initState n)
    let st_chal := (adv.C.postInit n).eval.applyState
      ((classicalOracleStep (stateQ := adv.C.stateQ n)
        (idChalState S U hU t n ek b)).applyState ((adv.C.preFinish n).eval.applyState st₁))
    let st_r := TwoPhaseOracleAdversary.runRounds r.val
      (fun i => adv.C.postStep n ⟨i.val, lt_trans i.isLt r.isLt⟩)
      (fun i => adv.C.postMerge n ⟨i.val, lt_trans i.isLt r.isLt⟩)
      (fun _ => uniEncState S n ek) st_chal
    let σ_r := (QProg.assocLR (S.ℓ_m n) (adv.C.stateQ n) (advQ n)).eval.applyState
      (joinState ((adv.C.postStep n r).eval.applyState st_r)
        (foldTensorStates (t' n) (adv.pirateAdvice n)))
    have hround : UnitaryOracleAdversary.runUnitaryRounds 1 (A_post.step n) (A_post.merge n) V
          (A_post.initState n) =
        (classicalOracleStep (stateQ := adv.C.stateQ n + advQ n)
          (fun m => (applyOnRightUnitary (S.ℓ_ct n) (envW S n)
            (reindexUnitary (hU n) V)).applyState (purePhi S n ek m))).applyState σ_r := by
      rw [UnitaryOracleAdversary.runUnitaryRounds_succ,
        UnitaryOracleAdversary.runUnitaryRounds_zero]
      dsimp only [A_post]
      simp only [hq, ↓reduceDIte]
      exact eval_singleB_round_classicalOracleStep (hU n) V (fun m => purePhi S n ek m) σ_r
    have henc : ∀ m : Fin (S.ℓ_m n) → Bool,
        ((S_id.enc n).fixParam ek).eval.applyState (basisState m) = S_id.encState n ek m :=
      fun m => by
        erw [QProg.eval_fixParam_applyState, joinState_basisState, ← QuantumEncScheme.encState_eq]
    rw [UnitaryOracleAdversary.succProb_eq, UnitaryOracleAdversary.runUnitaryOracle_eq, hround]
    dsimp only [A_post]
    simp only [hq, ↓reduceDIte]
    dsimp only [postFinishProg, σ_r]
    erw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
      classicalOracleStep_assocLR_joinState, QProg.eval_onLeft_joinState,
      QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_comp, CPTPChannel.comp_applyState,
      ← CPTPChannel.comp_applyState ((QProg.appendZero (w n) n).onLeft (adv.C.stateQ n)).eval,
      eval_onLeft_comp_classicalOracleStep]
    have hOV : (fun m => (QProg.appendZero (w n) n).eval.applyState
        ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
          (reindexUnitary (hU n) V)).applyState (purePhi S n ek m))) = OV := by
      funext m; rw [QProg.eval_appendZero_applyState]
    erw [hOV, TwoPhaseOracleAdversary.eval_compileRounds_applyState _ _ _ _ _ (fun _ => henc),
      ← runRounds_split_at r (adv.C.postStep n) (adv.C.postMerge n)
        (uniEncState S n ek) OV (S_id.encState n ek) st_chal,
      eval_piratesEvalProg_measureFirstBit]
    erw [← TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]
  obtain ⟨ε₀, hε₀, hb₀⟩ := hUSec A_post
  refine ⟨fun n => (adv.C.q₂ n : ℝ≥0) * ε₀ n, hε₀.polynomiallyBounded_mul adv.C.polyQ₂, fun n => ?_⟩
  rw [preMidCloneProb, midCloneProb]
  have hH0 : ∀ q c, H n q c 0 =
      piratesWinProb adv n q.2 c
        (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n q.1)
          (idChalState S U hU t n q.1 c) (fun _ => S_id.encState n q.1)) := fun q c => by
    dsimp only [H, OpostHyb]
    have hO : (fun (i : Fin (adv.C.q₂ n)) =>
        if i.val < 0 then uniEncState S n q.1 else S_id.encState n q.1) =
        fun _ => S_id.encState n q.1 := by
      funext i; simp only [Nat.not_lt_zero, ↓reduceIte]; rfl
    erw [hO]
  have hHq2 : ∀ q c, H n q c (adv.C.q₂ n) =
      piratesWinProb adv n q.2 c
        (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n q.1)
          (idChalState S U hU t n q.1 c) (fun _ => uniEncState S n q.1)) := fun q c => by
    dsimp only [H, OpostHyb]
    have hO : (fun (i : Fin (adv.C.q₂ n)) =>
        if i.val < adv.C.q₂ n then uniEncState S n q.1 else S_id.encState n q.1) =
        fun _ => uniEncState S n q.1 := by funext i; simp only [i.isLt, ↓reduceIte]
    erw [hO]
  have hsum0 : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
      ((1 / 2 : ℝ) * piratesWinProb adv n p.2 false
          (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
            (idChalState S U hU t n p.1 false) (fun _ => S_id.encState n p.1)) +
       (1 / 2 : ℝ) * piratesWinProb adv n p.2 true
          (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
            (idChalState S U hU t n p.1 true) (fun _ => S_id.encState n p.1)))) =
      ∑ q, (S.genDist n q).toReal * ((1 / 2 : ℝ) * H n q false 0 + (1 / 2 : ℝ) * H n q true 0) :=
    Finset.sum_congr rfl fun q _ => by rw [hH0 q false, hH0 q true]
  have hsum1 : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
      ((1 / 2 : ℝ) * piratesWinProb adv n p.2 false
          (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
            (idChalState S U hU t n p.1 false) (fun _ => uniEncState S n p.1)) +
       (1 / 2 : ℝ) * piratesWinProb adv n p.2 true
          (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
            (idChalState S U hU t n p.1 true) (fun _ => uniEncState S n p.1)))) =
      ∑ q, (S.genDist n q).toReal *
        ((1 / 2 : ℝ) * H n q false (adv.C.q₂ n) + (1 / 2 : ℝ) * H n q true (adv.C.q₂ n)) :=
    Finset.sum_congr rfl fun q _ => by rw [hHq2 q false, hHq2 q true]
  rw [hsum0, hsum1]
  by_cases hq : 0 < adv.C.q₂ n
  · have hstep_bd := Classical.choose_spec (hchoose n hq)
    let ek := ekStar n hq
    let dk := dkStar n hq
    let b := bStar n hq
    let r := rStar n hq
    let st₁ := TwoPhaseOracleAdversary.runRounds (adv.C.q₁ n)
      (adv.C.preStep n) (adv.C.preMerge n) (fun _ => uniEncState S n ek) (adv.C.initState n)
    let st_chal := (adv.C.postInit n).eval.applyState
      ((classicalOracleStep (stateQ := adv.C.stateQ n)
        (idChalState S U hU t n ek b)).applyState ((adv.C.preFinish n).eval.applyState st₁))
    have hsplit_O : ∀ (O_mid : (Fin (S.ℓ_m n) → Bool) → QubitState (w n + n)),
        adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n ek)
          (idChalState S U hU t n ek b)
          (fun i m =>
            if i.val < r.val then uniEncState S n ek m
            else if i.val = r.val then O_mid m
            else S_id.encState n ek m) =
        (adv.C.postFinish n).eval.applyState
          (TwoPhaseOracleAdversary.runRounds (adv.C.q₂ n - (r.val + 1))
            (fun i => adv.C.postStep n ⟨r.val + 1 + i.val, by omega⟩)
            (fun i => adv.C.postMerge n ⟨r.val + 1 + i.val, by omega⟩)
            (fun _ => S_id.encState n ek)
            ((adv.C.postMerge n r).eval.applyState
              ((classicalOracleStep (stateQ := adv.C.stateQ n) O_mid).applyState
                ((adv.C.postStep n r).eval.applyState
                  (TwoPhaseOracleAdversary.runRounds r.val
                    (fun i => adv.C.postStep n ⟨i.val, lt_trans i.isLt r.isLt⟩)
                    (fun i => adv.C.postMerge n ⟨i.val, lt_trans i.isLt r.isLt⟩)
                    (fun _ => uniEncState S n ek) st_chal))))) := by
      intro O_mid
      erw [TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]
      congr 1
      exact runRounds_split_at r (adv.C.postStep n) (adv.C.postMerge n)
        (uniEncState S n ek) O_mid (S_id.encState n ek) st_chal
    have hHaar_eq : haarIntegral (A_post.succProb n) = H n (ek, dk) b (r.val + 1) := by
      have hOr_succ : OpostHyb n ek (r.val + 1) =
          (fun i m =>
            if i.val < r.val then uniEncState S n ek m
            else if i.val = r.val then uniEncState S n ek m
            else S_id.encState n ek m) := by
        funext i m; dsimp only [OpostHyb]
        by_cases h1 : i.val < r.val
        · have h2 : i.val < r.val + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
        · by_cases h2 : i.val = r.val
          · have h3 : i.val < r.val + 1 := by omega
            simp only [h1, h3, ↓reduceIte]
            simp only [h2, ↓reduceIte]
          · have h3 : ¬ i.val < r.val + 1 := by omega
            simp only [h1, h2, h3, ↓reduceIte]; rfl
      have hH_rew : H n (ek, dk) b (r.val + 1) =
          piratesWinProb adv n dk b
            (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n ek)
              (idChalState S U hU t n ek b)
              (fun i m =>
                if i.val < r.val then uniEncState S n ek m
                else if i.val = r.val then uniEncState S n ek m
                else S_id.encState n ek m)) := by
        dsimp only [H]; erw [hOr_succ]; rfl
      rw [hH_rew, hsplit_O (uniEncState S n ek)]
      let OVfn : unitaryGroup (Fin (U.ℓ n) → Bool) ℂ →
          (Fin (S.ℓ_m n) → Bool) → QubitState (w n + n) := fun V m =>
        joinState ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
          (reindexUnitary (hU n) V)).applyState (purePhi S n ek m)) (zeroState n)
      have hOV_cont : ∀ m a c, Continuous (fun V => (OVfn V m).mat a c) := fun m a c => by
        have h := continuous_applyState_mat (QProg.appendZero (S.ℓ_ct n + envW S n) n).eval
          (fun V : unitaryGroup (Fin (U.ℓ n) → Bool) ℂ =>
            (applyOnRightUnitary (S.ℓ_ct n) (envW S n)
              (reindexUnitary (hU n) V)).applyState (purePhi S n ek m))
          (continuous_applyOnRightUnitary_reindex (hU n) (purePhi S n ek m)) a c
        simpa only [OVfn, QProg.eval_appendZero_applyState] using h
      have hmid_eq : ∀ σ : QubitState (S.ℓ_m n + adv.C.stateQ n),
          (classicalOracleStep (stateQ := adv.C.stateQ n) (uniEncState S n ek)).applyState σ =
          haarAvgState
            (fun V => (classicalOracleStep (stateQ := adv.C.stateQ n) (OVfn V)).applyState σ)
            (continuous_classicalOracleStep_mat OVfn hOV_cont σ) := fun σ => by
        have huni_fn : uniEncState S n ek =
            fun m => haarAvgState (fun V => OVfn V m) (hOV_cont m) :=
          funext fun m => uniEncState_eq_haarAvg S U hU n ek m
        rw [huni_fn]
        exact classicalOracleStep_haarAvgState OVfn hOV_cont σ
      erw [hmid_eq, CPTPChannel.applyState_haarAvgState, runRounds_haarAvgState,
        CPTPChannel.applyState_haarAvgState, piratesWinProb_haarAvgState]
      congr 1; funext V
      erw [hA_eval n hq V, hsplit_O]; rfl
    have hPRU_eq : (∑ k : Fin n → Bool, A_post.succProb n (U.unitary n k)) / (2 : ℝ) ^ n =
        H n (ek, dk) b r.val := by
      have hOr_r : OpostHyb n ek r.val =
          (fun i m =>
            if i.val < r.val then uniEncState S n ek m
            else if i.val = r.val then S_id.encState n ek m
            else S_id.encState n ek m) := by
        funext i m; dsimp only [OpostHyb]
        by_cases h1 : i.val < r.val
        · simp only [h1, ↓reduceIte]
        · by_cases h2 : i.val = r.val
          · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; rfl
          · simp only [h1, h2, ↓reduceIte]; rfl
      have hH_rew : H n (ek, dk) b r.val =
          piratesWinProb adv n dk b
            (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n ek)
              (idChalState S U hU t n ek b)
              (fun i m =>
                if i.val < r.val then uniEncState S n ek m
                else if i.val = r.val then S_id.encState n ek m
                else S_id.encState n ek m)) := by
        dsimp only [H]; erw [hOr_r]; rfl
      rw [hH_rew, hsplit_O (S_id.encState n ek)]
      let OKfn : (Fin n → Bool) → (Fin (S.ℓ_m n) → Bool) → QubitState (w n + n) := fun k m =>
        joinState ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
          (reindexUnitary (hU n) (U.unitary n k))).applyState (purePhi S n ek m)) (zeroState n)
      have hmid_eq : ∀ σ : QubitState (S.ℓ_m n + adv.C.stateQ n),
          (classicalOracleStep (stateQ := adv.C.stateQ n) (S_id.encState n ek)).applyState σ =
          uniformMixState
            (fun k => (classicalOracleStep (stateQ := adv.C.stateQ n) (OKfn k)).applyState σ) :=
        fun σ => by
          have hid_fn : S_id.encState n ek = fun m => uniformMixState (fun k => OKfn k m) :=
            funext fun m => identicalCopyScheme_encState_eq S U hU n ek m
          rw [hid_fn]
          exact classicalOracleStep_uniformMixState OKfn σ
      erw [hmid_eq, CPTPChannel.applyState_uniformMixState, runRounds_uniformMixState,
        CPTPChannel.applyState_uniformMixState, piratesWinProb_uniformMixState]
      rw [card_fin_bool_real]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      erw [hA_eval n hq (U.unitary n k), hsplit_O]; rfl
    have hstep : |H n (ek, dk) b (r.val + 1) - H n (ek, dk) b r.val| ≤ (ε₀ n : ℝ) := by
      rw [← hHaar_eq, ← hPRU_eq]
      exact hb₀ n
    rw [abs_sub_comm]
    calc |(∑ q, (S.genDist n q).toReal *
            ((1 / 2 : ℝ) * H n q false (adv.C.q₂ n) + (1 / 2 : ℝ) * H n q true (adv.C.q₂ n))) -
          (∑ q, (S.genDist n q).toReal *
            ((1 / 2 : ℝ) * H n q false 0 + (1 / 2 : ℝ) * H n q true 0))|
        ≤ (adv.C.q₂ n : ℝ) * |H n (ek, dk) b (r.val + 1) - H n (ek, dk) b r.val| := hstep_bd
      _ ≤ (adv.C.q₂ n : ℝ) * (ε₀ n : ℝ) := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (((adv.C.q₂ n : ℝ≥0) * ε₀ n : ℝ≥0) : ℝ) := by push_cast; rfl
  · have hq0 : adv.C.q₂ n = 0 := by omega
    rw [hq0, sub_self, abs_zero]
    exact NNReal.coe_nonneg _

end

end Papers.arxiv_2605_27647
