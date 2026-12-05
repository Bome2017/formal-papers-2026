module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Hashemian, "Quantum Sketches,
   Hashing, and Approximate Nearest Neighbors", arXiv:2602.19259,
   https://arxiv.org/abs/2602.19259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19259.Defs
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nayak's Lower Bound for Quantum Random Access Codes

This module formalizes Theorem 1 (`\label{thm:nayak}`, `main.tex:174-181`) and its self-contained
information-theoretic proof in Appendix A (`\label{sec:proof-nayak}`, `main.tex:484-547`) of
Sajjad Hashemian, *Quantum Sketches, Hashing, and Approximate Nearest Neighbors*
(`arXiv:2602.19259`).

## Main results

* `Papers.arxiv_2602_19259.holevoInformation_qrac_le`: Appendix A equation `eq:holevo`
  (`main.tex:505-508`), bounding the Holevo / classical–quantum mutual information of an `m`-qubit
  QRAC ensemble by `m` bits.
* `Papers.arxiv_2602_19259.mul_one_sub_binaryEntropy_le_holevoInformation`: Appendix A equation
  `eq:lower` (`main.tex:541-544`), proving `n (1 - h(p)) ≤ χ(U_n, ρ)` via the chain rule,
  Holevo's bound, and Fano's inequality.
* `Papers.arxiv_2602_19259.nayak_qrac_dim_lower_bound`: generalized Nayak lower bound
  `(1 - h(p)) * n ≤ log₂ |ι|` for any finite-dimensional Hilbert space `ℂ^ι`.
* `Papers.arxiv_2602_19259.nayak_qrac_lower_bound`: Theorem 1 (`thm:nayak`, `main.tex:174-181`),
  `(1 - h(p)) * n ≤ m` for every `(n, m, p)`-QRAC with `p ≥ 1 / 2`.
* `Papers.arxiv_2602_19259.nayak_qrac_omega_linear`: linear `Ω(n)` scaling for constant
  `p > 1 / 2` (`main.tex:180`).
-/

public section

namespace Papers.arxiv_2602_19259

open Matrix Finset Cslib.Quantum Cslib.Probability.PMF
open scoped ComplexOrder

section Helpers

variable {α β γ ι : Type*}

private theorem povm_densityProb_sum [Fintype α] [Fintype ι] [DecidableEq ι]
    (M : POVM α ι) (s : Finset β) (f : β → Matrix ι ι ℂ) (a : α) :
    M.densityProb (∑ b ∈ s, f b) a = ∑ b ∈ s, M.densityProb (f b) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [POVM.densityProb]
  | insert b s hbs ih =>
    rw [Finset.sum_insert hbs, POVM.densityProb_add, ih, Finset.sum_insert hbs]

private theorem isDensityMatrix_avg [Fintype α] [Fintype ι]
    (p : PMF α) {ρ : α → Matrix ι ι ℂ} (hρ : ∀ a, IsDensityMatrix (ρ a)) :
    IsDensityMatrix (∑ a : α, (p a).toReal • ρ a) := by
  classical
  refine ⟨?_, ?_⟩
  · refine posSemidef_sum _ fun a _ ↦ ?_
    have hnn : (0 : ℝ) ≤ (p a).toReal := ENNReal.toReal_nonneg
    have hsmul : (p a).toReal • ρ a =
        ((Real.sqrt (p a).toReal : ℂ) • (1 : Matrix ι ι ℂ)) * ρ a *
          ((Real.sqrt (p a).toReal : ℂ) • (1 : Matrix ι ι ℂ))ᴴ := by
      rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
      ext i j
      simp [Complex.real_smul]
    rw [hsmul]
    exact (hρ a).posSemidef.mul_mul_conjTranspose_same _
  · rw [trace_sum]
    have hterm (a : α) : ((p a).toReal • ρ a).trace = ((p a).toReal : ℂ) := by
      rw [trace_smul, (hρ a).trace_eq_one, Complex.real_smul, mul_one]
    simp_rw [hterm]
    exact_mod_cast sum_toReal p

private theorem holevoInformation_uniform_congr [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [Fintype ι] [DecidableEq ι] (e : α ≃ β) (ρ : α → Matrix ι ι ℂ) :
    holevoInformation (uniformOfFintype α) ρ =
      holevoInformation (uniformOfFintype β) (fun b ↦ ρ (e.symm b)) := by
  have hcard : Fintype.card α = Fintype.card β := Fintype.card_congr e
  have hu (b : β) :
      ((uniformOfFintype β) b).toReal = ((uniformOfFintype α) (e.symm b)).toReal := by
    simp [uniformOfFintype_apply, hcard]
  simp only [holevoInformation]
  congr 1
  · congr 1
    rw [← Equiv.sum_comp e.symm]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hu b]
  · rw [← Equiv.sum_comp e.symm]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hu b]

/-- Chain rule for Holevo information on a uniform product ensemble `(α × β, ρ)`:
`χ(U_{α×β}, ρ) = χ(U_α, a ↦ E_b[ρ(a,b)]) + E_a[χ(U_β, b ↦ ρ(a,b))]` (telescoping identity on
`holevoInformation`, corresponding to Appendix A `main.tex:513`). -/
private theorem holevoInformation_uniform_prod [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [Fintype ι] [DecidableEq ι] (ρ : α × β → Matrix ι ι ℂ) :
    holevoInformation (uniformOfFintype (α × β)) ρ =
      holevoInformation (uniformOfFintype α)
          (fun a ↦ ∑ b : β, ((uniformOfFintype β) b).toReal • ρ (a, b)) +
        ∑ a : α, ((uniformOfFintype α) a).toReal *
          holevoInformation (uniformOfFintype β) (fun b ↦ ρ (a, b)) := by
  have hwt (a : α) (b : β) :
      ((uniformOfFintype (α × β)) (a, b)).toReal =
        ((uniformOfFintype α) a).toReal * ((uniformOfFintype β) b).toReal := by
    simp only [uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
      ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_inv]
  have havg :
      ∑ z : α × β, ((uniformOfFintype (α × β)) z).toReal • ρ z =
        ∑ a : α, ((uniformOfFintype α) a).toReal •
          (∑ b : β, ((uniformOfFintype β) b).toReal • ρ (a, b)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hwt a b, smul_smul]
  have hEnt :
      ∑ z : α × β, ((uniformOfFintype (α × β)) z).toReal * vonNeumannEntropy (ρ z) =
        ∑ a : α, ((uniformOfFintype α) a).toReal *
          ∑ b : β, ((uniformOfFintype β) b).toReal * vonNeumannEntropy (ρ (a, b)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hwt a b, mul_assoc]
  simp only [holevoInformation, havg, hEnt, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Single-bit Fano + Holevo data-processing step (Appendix A, `main.tex:517-539`): if a binary
POVM `M` guesses a uniformly random bit `b : Bool` from `σ b` with probability at least
`p ≥ 1 / 2` for each `b`, then `1 - h(p) ≤ χ(U_Bool, σ)`. -/
private theorem one_sub_binaryEntropy_le_holevoInformation_bool [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 1 / 2 ≤ p) {σ : Bool → Matrix ι ι ℂ} (hσ : ∀ b, IsDensityMatrix (σ b))
    (M : POVM Bool ι) (hsucc : ∀ b : Bool, p ≤ M.densityProb (σ b) b) :
    1 - binaryEntropy p ≤ holevoInformation (uniformOfFintype Bool) σ := by
  let u : PMF Bool := uniformOfFintype Bool
  let joint : PMF (Bool × Bool) :=
    u.bind fun b ↦ (M.measureDensity (σ b) (hσ b)).map (b, ·)
  have hholevo : mutualInfo joint ≤ holevoInformation u σ :=
    mutualInfo_measureDensity_le_holevoInformation u hσ M
  -- Swap `joint` to `(guess, hidden)` for Fano's inequality.
  let swapped : PMF (Bool × Bool) := joint.map Prod.swap
  have hswap_fst : swapped.map Prod.fst = joint.map Prod.snd := by
    simp only [swapped, PMF.map_comp]; rfl
  have hswap_snd : swapped.map Prod.snd = joint.map Prod.fst := by
    simp only [swapped, PMF.map_comp]; rfl
  have hjoint_fst : joint.map Prod.fst = u := by
    simp only [joint, PMF.map_bind, PMF.map_comp]
    have hid (b : Bool) :
        (M.measureDensity (σ b) (hσ b)).map (Prod.fst ∘ (b, ·)) = PMF.pure b := by
      ext y
      rw [PMF.map_apply, PMF.pure_apply]
      by_cases hy : y = b
      · subst hy
        simpa using (M.measureDensity (σ y) (hσ y)).tsum_coe
      · simp [hy]
    simp_rw [hid]
    exact PMF.bind_pure u
  have hmi_swap : mutualInfo swapped = mutualInfo joint := by
    have h1 : mutualInfo swapped =
        entropy (swapped.map Prod.fst) + entropy (swapped.map Prod.snd) - entropy swapped := by
      have hid : swapped.map (fun ab : Bool × Bool ↦ (ab.1, ab.2)) = swapped := PMF.map_id swapped
      simpa only [hid] using mutualInfo_map swapped Prod.fst Prod.snd
    have h2 : mutualInfo joint =
        entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint := by
      have hid : joint.map (fun ab : Bool × Bool ↦ (ab.1, ab.2)) = joint := PMF.map_id joint
      simpa only [hid] using mutualInfo_map joint Prod.fst Prod.snd
    rw [h1, h2, hswap_fst, hswap_snd, entropy_map_of_injective joint Prod.swap_injective]
    ring
  have hH_u : entropy u = 1 := by
    rw [entropy_uniform, Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
  -- Fano's inequality for a binary hidden variable: `H(X | G) ≤ h(Pe)`.
  have hfano : conditionalEntropy swapped ≤
      binaryEntropy (swapped.toOuterMeasure {z : Bool × Bool | z.1 ≠ z.2}).toReal := by
    have hf := conditionalEntropy_le_binEntropy_add_mul_logb swapped id
    rw [show Real.logb 2 ((Fintype.card Bool : ℝ) - 1) = 0 by norm_num, mul_zero, add_zero] at hf
    simpa only [id_eq, ← binaryEntropy_eq_div_log_two] using hf
  -- Compute the success probability `Pr[G = X] ≥ p`.
  set Pe : ℝ := (swapped.toOuterMeasure {z : Bool × Bool | z.1 ≠ z.2}).toReal with hPe_def
  have hPe_nonneg : 0 ≤ Pe := ENNReal.toReal_nonneg
  have hcomp :
      (swapped.toOuterMeasure {z : Bool × Bool | z.1 = z.2}).toReal + Pe = 1 := by
    simpa only [Set.compl_ofPred, ne_eq] using
      toOuterMeasure_toReal_add_compl swapped {z : Bool × Bool | z.1 = z.2}
  have hsucc_eq :
      (swapped.toOuterMeasure {z : Bool × Bool | z.1 = z.2}).toReal =
        ∑ b : Bool, (u b).toReal * M.densityProb (σ b) b := by
    rw [show swapped.toOuterMeasure {z : Bool × Bool | z.1 = z.2} =
        joint.toOuterMeasure {z : Bool × Bool | z.1 = z.2} by
      rw [PMF.toOuterMeasure_map_apply]
      congr 1
      ext ⟨a, b⟩
      simp [eq_comm]]
    rw [toOuterMeasure_toReal_eq_sum_ite, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hdiag (g : Bool) :
        (joint (b, g)).toReal = (u b).toReal * M.densityProb (σ b) g := by
      have hjb : joint (b, g) = u b * M.measureDensity (σ b) (hσ b) g := by
        simp only [joint, PMF.bind_apply, PMF.map_apply, tsum_fintype]
        rw [Finset.sum_eq_single b]
        · congr 1
          rw [Finset.sum_eq_single g]
          · simp
          · intro g' _ hg'; simp [Ne.symm hg']
          · intro h; exact absurd (Finset.mem_univ g) h
        · intro b' _ hb'
          exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ by
            simp [Prod.mk.injEq, Ne.symm hb'])
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [hjb, ENNReal.toReal_mul, POVM.measureDensity_apply,
        ENNReal.toReal_ofReal (M.densityProb_nonneg (hσ b).posSemidef g)]
    rw [Finset.sum_eq_single b]
    · simp only [Set.mem_ofPred_eq, ite_true, mul_one, hdiag b]
    · intro g _ hg
      simp only [Set.mem_ofPred_eq, Ne.symm hg, ite_false, mul_zero]
    · intro h; exact absurd (Finset.mem_univ b) h
  have hsucc_ge : p ≤ (swapped.toOuterMeasure {z : Bool × Bool | z.1 = z.2}).toReal := by
    rw [hsucc_eq]
    calc
      p = ∑ b : Bool, (u b).toReal * p := by
        rw [← Finset.sum_mul, sum_toReal u, one_mul]
      _ ≤ ∑ b : Bool, (u b).toReal * M.densityProb (σ b) b :=
        Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hsucc b) ENNReal.toReal_nonneg
  have hPe_le : Pe ≤ 1 - p := by linarith
  have hbin_le : binaryEntropy Pe ≤ binaryEntropy p := by
    rw [← binaryEntropy_one_sub p]
    exact binaryEntropy_mono_on_Icc_zero_half hPe_nonneg (by linarith) hPe_le
  have hmi_eq : mutualInfo joint = 1 - conditionalEntropy swapped := by
    rw [← hmi_swap, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, hswap_snd, hjoint_fst,
      hH_u]
  linarith

end Helpers

section Nayak

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Appendix A, equation `eq:holevo` (`main.tex:505-508`): for an `(n, m, p)`-QRAC, the Holevo
information of the uniform ensemble is at most `m` bits. -/
theorem holevoInformation_qrac_le {n m : ℕ} {p : ℝ} (Q : QRAC n m p) :
    holevoInformation (uniformOfFintype (Fin n → Bool)) Q.encode ≤ (m : ℝ) := by
  refine (holevoInformation_le_logb_card (uniformOfFintype (Fin n → Bool))
    Q.isDensityMatrix_encode).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-- Appendix A, equation `eq:lower` (`main.tex:541-544`): for any `(n, ι, p)`-QRAC with
`p ≥ 1 / 2`, the Holevo information of the uniform ensemble is at least `n (1 - h(p))`. -/
theorem mul_one_sub_binaryEntropy_le_holevoInformation {n : ℕ} {p : ℝ} (hp : 1 / 2 ≤ p)
    (Q : GenQRAC n ι p) :
    (1 - binaryEntropy p) * (n : ℝ) ≤
      holevoInformation (uniformOfFintype (Fin n → Bool)) Q.encode := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero]
    exact holevoInformation_nonneg _ Q.isDensityMatrix_encode
  | succ n ih =>
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).symm
    let ρ' : Bool × (Fin n → Bool) → Matrix ι ι ℂ := fun by_ ↦ Q.encode (e.symm by_)
    have hρ' : ∀ z, IsDensityMatrix (ρ' z) := fun z ↦ Q.isDensityMatrix_encode (e.symm z)
    let U := uniformOfFintype (Bool × (Fin n → Bool))
    have hcongr :
        holevoInformation (uniformOfFintype (Fin (n + 1) → Bool)) Q.encode =
          holevoInformation U ρ' :=
      holevoInformation_uniform_congr e Q.encode
    rw [hcongr, holevoInformation_uniform_prod ρ']
    -- Step 1: Bound the first bit's information `I(X_0 : B) ≥ 1 - h(p)`.
    have hbit0 :
        1 - binaryEntropy p ≤
          holevoInformation (uniformOfFintype Bool)
            (fun b ↦ ∑ y : Fin n → Bool,
              ((uniformOfFintype (Fin n → Bool)) y).toReal • ρ' (b, y)) := by
      refine one_sub_binaryEntropy_le_holevoInformation_bool hp
        (fun b ↦ isDensityMatrix_avg (uniformOfFintype (Fin n → Bool)) (fun y ↦ hρ' (b, y)))
        (Q.decode 0) (fun b ↦ ?_)
      rw [povm_densityProb_sum]
      calc
        p = ∑ y : Fin n → Bool, ((uniformOfFintype (Fin n → Bool)) y).toReal * p := by
          rw [← Finset.sum_mul, sum_toReal, one_mul]
        _ ≤ ∑ y : Fin n → Bool,
            ((uniformOfFintype (Fin n → Bool)) y).toReal *
              (Q.decode 0).densityProb (ρ' (b, y)) b := by
          refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have h0 : e.symm (b, y) 0 = b := by simp [e]
          simpa only [ρ', h0] using Q.success_prob (e.symm (b, y)) 0
        _ = ∑ y : Fin n → Bool,
            (Q.decode 0).densityProb
              (((uniformOfFintype (Fin n → Bool)) y).toReal • ρ' (b, y)) b := by
          refine Finset.sum_congr rfl fun y _ ↦ (POVM.densityProb_smul _ _ _ _).symm
    -- Step 2: Apply the induction hypothesis to the `n`-bit suffix conditioned on `X_0 = b`.
    have hrest (b : Bool) :
        (1 - binaryEntropy p) * (n : ℝ) ≤
          holevoInformation (uniformOfFintype (Fin n → Bool)) (fun y ↦ ρ' (b, y)) := by
      let Qb : GenQRAC n ι p :=
        { encode := fun y ↦ ρ' (b, y)
          isDensityMatrix_encode := fun y ↦ hρ' (b, y)
          decode := fun i ↦ Q.decode i.succ
          success_prob := fun y i ↦ by
            have hi : e.symm (b, y) i.succ = y i := by simp [e]
            simpa only [ρ', hi] using Q.success_prob (e.symm (b, y)) i.succ }
      exact ih Qb
    have hsum_rest :
        (1 - binaryEntropy p) * (n : ℝ) ≤
          ∑ b : Bool, ((uniformOfFintype Bool) b).toReal *
            holevoInformation (uniformOfFintype (Fin n → Bool)) (fun y ↦ ρ' (b, y)) := by
      calc
        (1 - binaryEntropy p) * (n : ℝ)
          = ∑ b : Bool, ((uniformOfFintype Bool) b).toReal *
              ((1 - binaryEntropy p) * (n : ℝ)) := by
            rw [← Finset.sum_mul, sum_toReal, one_mul]
        _ ≤ ∑ b : Bool, ((uniformOfFintype Bool) b).toReal *
              holevoInformation (uniformOfFintype (Fin n → Bool)) (fun y ↦ ρ' (b, y)) :=
            Finset.sum_le_sum fun b _ ↦
              mul_le_mul_of_nonneg_left (hrest b) ENNReal.toReal_nonneg
    push_cast
    linarith

/-- Generalized Nayak lower bound for arbitrary finite Hilbert space dimension `|ι|`:
any `(n, ι, p)`-QRAC with `p ≥ 1 / 2` satisfies `(1 - h(p)) * n ≤ log₂ |ι|`. -/
theorem nayak_qrac_dim_lower_bound {n : ℕ} {p : ℝ} (hp : 1 / 2 ≤ p) (Q : GenQRAC n ι p) :
    (1 - binaryEntropy p) * (n : ℝ) ≤ Real.logb 2 (Fintype.card ι) :=
  (mul_one_sub_binaryEntropy_le_holevoInformation hp Q).trans
    (holevoInformation_le_logb_card (uniformOfFintype (Fin n → Bool)) Q.isDensityMatrix_encode)

/-- **Theorem 1 (`thm:nayak`, `main.tex:174-181`)**: Nayak's lower bound for quantum random access
codes. If an `(n, m, p)`-QRAC exists with `p ≥ 1 / 2`, then `(1 - h(p)) * n ≤ m`. -/
theorem nayak_qrac_lower_bound {n m : ℕ} {p : ℝ} (hp : 1 / 2 ≤ p) (Q : QRAC n m p) :
    (1 - binaryEntropy p) * (n : ℝ) ≤ (m : ℝ) :=
  (mul_one_sub_binaryEntropy_le_holevoInformation hp Q).trans (holevoInformation_qrac_le Q)

/-- Asymptotic corollary of Theorem 1 (`main.tex:180`): for every constant `p > 1 / 2`, there is a
strictly positive constant `c = 1 - h(p) > 0` such that every `(n, m, p)`-QRAC requires
`m ≥ c * n`, i.e., `m = Ω(n)`. -/
theorem nayak_qrac_omega_linear {p : ℝ} (hp : 1 / 2 < p) :
    ∃ c > 0, ∀ (n m : ℕ), Nonempty (QRAC n m p) → c * (n : ℝ) ≤ (m : ℝ) :=
  ⟨1 - binaryEntropy p, one_sub_binaryEntropy_pos hp,
    fun _ _ ⟨Q⟩ ↦ nayak_qrac_lower_bound hp.le Q⟩

end Nayak

end Papers.arxiv_2602_19259
