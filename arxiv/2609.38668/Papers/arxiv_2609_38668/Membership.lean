module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38668.BlockNoise
public import Papers.arxiv_2609_38668.Security
public import Papers.arxiv_2609_38668.MembershipTest

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Known-Key Membership Experiment and Proposition 9.3 (`arXiv:2609.38668v1`)

Formalizes Section 9.2 (Proposition 9.3, `\label{prop:membership}`, `\eqref{eq:fn}`,
`\eqref{eq:fp}`) of Andrea Rondelli, *"Z-Sigil: A Public-Key Cryptosystem with Chained Selection
over a Fiber Bundle of Module-Lattice Keys"* (`arXiv:2609.38668v1`): the fixed-index membership
experiment, false-negative Bernstein bound, two-hybrid Module-LWE false-positive reduction, and
distinguishing-gap theorems.

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_38668`.

* **Fixed-index membership experiment and false negatives (`\eqref{eq:fn}`)**:
  `membershipExpPMF`, `membershipExpPMF_def`, `membership_falseNegative_le`,
  `membership_falseNegative_default`, `membership_falseNegative_default_lt`.
* **Module-LWE hybrids and false positives (`\eqref{eq:fp}`)**: `memStep1Dist`,
  `memStep1Dist_def`, `memHybrid1`, `memHybrid1_def`, `memStep2Dist`, `memStep2Dist_def`,
  `memHybrid2`, `memHybrid2_def`, `mlweRealPMF_bind_memStep1Dist`,
  `mlweUniformPMF_bind_memStep1Dist`, `mlweRealPMF_bind_memStep2Dist`,
  `mlweUniformPMF_bind_memStep2Dist`, `memHybrid2_eq_uniform_coeffTest`,
  `pmfAcceptProb_memHybrid2`, `membership_falsePositive_le`, `membership_falsePositive_default`.
* **Proposition 9.3 distinguishing gap (`\label{prop:membership}`)**:
  `proposition_9_3_distinguishing_gap`, `proposition_9_3_distinguishing_gap_adv`.

## Source correspondence

* Section 9.2, Proposition 9.3 (`\label{prop:membership}`, `\eqref{eq:fn}`, `\eqref{eq:fp}`,
  lines 903–919): `membershipExpPMF`, `memStep1Dist`, `memHybrid1`, `memStep2Dist`, `memHybrid2`,
  `membership_falseNegative_*`, `membership_falsePositive_*`,
  `proposition_9_3_distinguishing_gap*`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2609_38668

/-! ### Internal PMF and counting combinators -/

section InternalHelpers

private lemma pmf_bind_comm {α β γ : Type*} (P : PMF α) (Q : PMF β) (f : α → β → PMF γ) :
    (P.bind fun a ↦ Q.bind fun b ↦ f a b) = Q.bind fun b ↦ P.bind fun a ↦ f a b := by
  ext c
  simp only [PMF.bind_apply]
  have hmul : ∀ a, P a * (∑' b, Q b * f a b c) = ∑' b, P a * (Q b * f a b c) :=
    fun a ↦ ENNReal.tsum_mul_left.symm
  simp_rw [hmul]
  rw [tsum_comm]
  refine tsum_congr fun b ↦ (ENNReal.tsum_mul_left.symm.trans (tsum_congr fun a ↦ ?_)).symm
  rw [← mul_assoc, mul_comm (Q b) (P a), mul_assoc]

private lemma pmf_bind_comm2 {α₁ α₂ β γ : Type*} (P₁ : PMF α₁) (P₂ : PMF α₂)
    (Q : PMF β) (F : α₁ → α₂ → β → PMF γ) :
    (P₁.bind fun a₁ ↦ P₂.bind fun a₂ ↦ Q.bind fun b ↦ F a₁ a₂ b) =
      Q.bind fun b ↦ P₁.bind fun a₁ ↦ P₂.bind fun a₂ ↦ F a₁ a₂ b := by
  have h1 : (fun a₁ ↦ P₂.bind fun a₂ ↦ Q.bind fun b ↦ F a₁ a₂ b) =
      fun a₁ ↦ Q.bind fun b ↦ P₂.bind fun a₂ ↦ F a₁ a₂ b :=
    funext fun a₁ ↦ pmf_bind_comm P₂ Q (F a₁)
  rw [h1, pmf_bind_comm P₁ Q]

private lemma pmf_bind_comm3 {α₁ α₂ α₃ β γ : Type*} (P₁ : PMF α₁) (P₂ : PMF α₂) (P₃ : PMF α₃)
    (Q : PMF β) (F : α₁ → α₂ → α₃ → β → PMF γ) :
    (P₁.bind fun a₁ ↦ P₂.bind fun a₂ ↦ P₃.bind fun a₃ ↦ Q.bind fun b ↦ F a₁ a₂ a₃ b) =
      Q.bind fun b ↦ P₁.bind fun a₁ ↦ P₂.bind fun a₂ ↦ P₃.bind fun a₃ ↦ F a₁ a₂ a₃ b := by
  have h1 : (fun a₁ ↦ P₂.bind fun a₂ ↦ P₃.bind fun a₃ ↦ Q.bind fun b ↦ F a₁ a₂ a₃ b) =
      fun a₁ ↦ Q.bind fun b ↦ P₂.bind fun a₂ ↦ P₃.bind fun a₃ ↦ F a₁ a₂ a₃ b :=
    funext fun a₁ ↦ pmf_bind_comm2 P₂ P₃ Q (F a₁)
  rw [h1, pmf_bind_comm P₁ Q]

private lemma pmf_map_congr_support {α β : Type*} (P : PMF α) {f g : α → β}
    (h : ∀ x ∈ P.support, f x = g x) : P.map f = P.map g := by
  ext y
  simp only [PMF.map_apply]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ P.support
  · rw [h x hx]
  · have hx0 : P x = 0 := by simpa [PMF.mem_support_iff] using hx
    simp [hx0]

private lemma pmf_bind_congr_support {α β : Type*} (P : PMF α) {f g : α → PMF β}
    (h : ∀ x ∈ P.support, f x = g x) : P.bind f = P.bind g := by
  ext y
  simp only [PMF.bind_apply]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ P.support
  · rw [h x hx]
  · have hx0 : P x = 0 := by simpa [PMF.mem_support_iff] using hx
    simp [hx0]

private lemma bind_finPiPMF_update_pure {α : Type*} {m : ℕ} (p : Fin m → PMF α) (j : Fin m)
    (Q : PMF α) :
    (Q.bind fun y ↦ finPiPMF (Function.update p j (PMF.pure y))) =
      finPiPMF (Function.update p j Q) := by
  classical
  ext b
  rw [PMF.bind_apply, finPiPMF_apply]
  have hterm : ∀ y : α, Q y * finPiPMF (Function.update p j (PMF.pure y)) b =
      if y = b j then Q (b j) * ∏ t ∈ Finset.univ.erase j, p t (b t) else 0 := fun y ↦ by
    rw [finPiPMF_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      Function.update_self, PMF.pure_apply]
    have hrest : (∏ t ∈ Finset.univ.erase j, Function.update p j (PMF.pure y) t (b t)) =
        ∏ t ∈ Finset.univ.erase j, p t (b t) :=
      Finset.prod_congr rfl fun t ht ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
    rw [hrest]
    by_cases hy : b j = y
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  simp_rw [hterm, tsum_ite_eq]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun t ht ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]

private lemma finPiPMF_zero_eq {α : Type*} (p : Fin 0 → PMF α) :
    finPiPMF p = PMF.pure finZeroElim := by
  ext f
  rw [finPiPMF_apply, Fin.prod_univ_zero, PMF.pure_apply, ite_eq_left (Subsingleton.elim _ _)]

private lemma finPiPMF_succ_eq {α : Type*} {m : ℕ} (p : Fin (m + 1) → PMF α) :
    finPiPMF p = (p 0).bind fun x ↦ (finPiPMF fun i ↦ p i.succ).map (Fin.cons x) := by
  classical
  ext f
  rw [finPiPMF_apply, Fin.prod_univ_succ, PMF.bind_apply]
  have hpt (x : α) : p 0 x * ((finPiPMF fun i ↦ p i.succ).map (Fin.cons x)) f =
      if x = f 0 then p 0 (f 0) * ∏ i : Fin m, p i.succ (f i.succ) else 0 := by
    rw [PMF.map_apply]
    split_ifs with hx
    · subst hx; congr 1
      refine (tsum_eq_single (Fin.tail f) fun g hg ↦ ?_).trans
        (by rw [finPiPMF_apply]; simp; rfl)
      simp [show f ≠ Fin.cons (f 0) g from fun h ↦
        hg (by ext i; simpa [Fin.tail] using (congrFun h i.succ).symm)]
    · refine mul_eq_zero_of_right _ ((tsum_congr fun a ↦ ?_).trans tsum_zero)
      simp [show f ≠ Fin.cons x a from fun h ↦ hx (by simpa using (congrFun h 0).symm)]
  simp_rw [hpt]
  rw [tsum_ite_eq]

private lemma finPiPMF_bind_map {α β γ : Type*} :
    ∀ {m : ℕ} (p : Fin m → PMF α) (q : Fin m → PMF β) (φ : Fin m → α → β → γ),
      ((finPiPMF p).bind fun f ↦ (finPiPMF q).map fun g i ↦ φ i (f i) (g i)) =
        finPiPMF fun i ↦ (p i).bind fun a ↦ (q i).map (φ i a)
  | 0, p, q, φ => by
    rw [finPiPMF_zero_eq, finPiPMF_zero_eq, finPiPMF_zero_eq]
    simp only [PMF.pure_bind, PMF.pure_map]
    exact congrArg PMF.pure (funext fun i ↦ Fin.elim0 i)
  | m + 1, p, q, φ => by
    rw [finPiPMF_succ_eq p, finPiPMF_succ_eq q,
      finPiPMF_succ_eq (fun i ↦ (p i).bind fun a ↦ (q i).map (φ i a))]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind (p 0)) (funext fun x ↦ ?_)
    rw [pmf_bind_comm]
    refine congrArg (PMF.bind (q 0)) (funext fun y ↦ ?_)
    have ih := finPiPMF_bind_map (fun i ↦ p i.succ) (fun i ↦ q i.succ) (fun i ↦ φ i.succ)
    have hmap := congrArg (PMF.map (@Fin.cons m (fun _ ↦ γ) (φ 0 x y))) ih
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hmap
    refine Eq.trans ?_ hmap
    refine congrArg (PMF.bind _) (funext fun f' ↦ congrArg (PMF.map · _) (funext fun g' ↦ ?_))
    exact funext (Fin.cases rfl fun _ ↦ rfl)

private lemma finPiPMF_map_comp {α β : Type*} :
    ∀ {m : ℕ} (p : Fin m → PMF α) (f : α → β),
      (finPiPMF p).map (fun x i ↦ f (x i)) = finPiPMF fun i ↦ (p i).map f
  | 0, p, f => by
    rw [finPiPMF_zero_eq, finPiPMF_zero_eq, PMF.pure_map]
    exact congrArg PMF.pure (funext fun i ↦ Fin.elim0 i)
  | m + 1, p, f => by
    rw [finPiPMF_succ_eq p, finPiPMF_succ_eq (fun i ↦ (p i).map f)]
    simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind (p 0)) (funext fun x ↦ ?_)
    have ih := finPiPMF_map_comp (fun i ↦ p i.succ) f
    have hmap := congrArg (PMF.map (@Fin.cons m (fun _ ↦ β) (f x))) ih
    simp only [PMF.map_comp, Function.comp_def] at hmap
    refine Eq.trans ?_ hmap
    refine congrArg (PMF.map · (finPiPMF fun i ↦ p i.succ)) (funext fun g ↦ ?_)
    exact funext (Fin.cases rfl fun _ ↦ rfl)

private lemma finPiPMF_map_eval {α : Type*} {m : ℕ} (p : Fin m → PMF α) (t : Fin m) :
    (finPiPMF p).map (fun f ↦ f t) = p t := by
  classical
  let σ : Fin m ≃ Fin m := Equiv.swap ⟨0, t.pos⟩ t
  let eswap : (Fin m → α) ≃ (Fin m → α) := Equiv.piCongrLeft' (fun _ ↦ α) σ
  have hpi : (finPiPMF (fun i ↦ p (σ i))).map eswap = finPiPMF p := by
    ext f
    rw [PMF.map_apply, tsum_eq_single (eswap.symm f)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, finPiPMF_apply]
      refine Fintype.prod_equiv σ _ _ fun j ↦ ?_
      simp [eswap]
    · intro f' hf'; simp [show f ≠ eswap f' from fun h ↦ hf' (by rw [h]; simp)]
  have hev : (fun f : Fin m → α ↦ f t) ∘ eswap =
      (fun g : Fin 1 → α ↦ g 0) ∘ (fun f : Fin m → α ↦ fun i : Fin 1 ↦ f (Fin.castLE t.pos i)) := by
    ext f
    have h0 : Fin.castLE t.pos (0 : Fin 1) = ⟨0, t.pos⟩ := rfl
    simp [eswap, σ, h0]
  rw [← hpi, PMF.map_comp, hev, ← PMF.map_comp, finPiPMF_map_castLE t.pos]
  ext y
  rw [PMF.map_apply, tsum_eq_single (fun _ : Fin 1 ↦ y)]
  · have h0 : Fin.castLE t.pos (0 : Fin 1) = ⟨0, t.pos⟩ := rfl
    simp [finPiPMF_apply, h0, σ]
  · intro g hg
    simp [show y ≠ g 0 from fun h ↦ hg (by ext i; rw [Subsingleton.elim i 0, h])]

private lemma finPiPMF_succ_snoc {α : Type*} {k : ℕ} (p : Fin (k + 1) → PMF α) :
    (finPiPMF p).map (fun h ↦ (Fin.init h, h (Fin.last k))) =
      (finPiPMF fun i : Fin k ↦ p i.castSucc).bind fun f ↦
        (p (Fin.last k)).map fun g ↦ (f, g) := by
  classical
  let e : (Fin (k + 1) → α) ≃ (Fin k → α) × α :=
    { toFun := fun h ↦ (Fin.init h, h (Fin.last k))
      invFun := fun fg ↦ Fin.snoc fg.1 fg.2
      left_inv := fun h ↦ Fin.snoc_init_self h
      right_inv := fun ⟨f, g⟩ ↦ Prod.ext (by ext i; simp) (by simp) }
  ext ⟨f, g⟩
  change ((finPiPMF p).map e) (f, g) = _
  rw [PMF.map_apply, tsum_eq_single (e.symm (f, g))]
  · rw [PMF.bind_apply, tsum_eq_single f]
    · rw [PMF.map_apply, tsum_eq_single g]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, finPiPMF_apply, Fin.prod_univ_castSucc]
        simp [e]
      · intro g' hg'; simp [hg'.symm]
    · intro f' hf'
      rw [PMF.map_apply]
      refine mul_eq_zero_of_right _ ((tsum_congr fun g' ↦ ?_).trans tsum_zero)
      simp [show (f, g) ≠ (f', g') from fun h ↦ hf' (Prod.ext_iff.mp h).1.symm]
  · intro h hh; simp [show (f, g) ≠ e h from fun heq ↦ hh (by rw [heq]; simp)]

private lemma pmf_le_of_false_imp_true {α : Type*} (P : PMF α) (f g : α → Bool)
    (h : ∀ x ∈ P.support, f x = false → g x = true) :
    (P.map f) false ≤ (P.map g) true := by
  classical
  simp only [PMF.map_apply]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hx : x ∈ P.support
  · by_cases hf : f x = false
    · simp [hf, h x hx hf]
    · simp [Ne.symm hf]
  · have hx0 : P x = 0 := by simpa [PMF.mem_support_iff] using hx
    simp [hx0]

private lemma pmfAcceptProb_not (P : PMF Bool) :
    pmfAcceptProb (P.map (!·)) = (P false).toReal := by
  classical
  rw [pmfAcceptProb_def, PMF.map_apply, tsum_fintype]
  simp

private lemma pmfAcceptProb_add_not (P : PMF Bool) :
    pmfAcceptProb P + pmfAcceptProb (P.map (!·)) = 1 := by
  rw [pmfAcceptProb_def, pmfAcceptProb_not,
    ← ENNReal.toReal_add (PMF.apply_ne_top P true) (PMF.apply_ne_top P false)]
  have hsum : P true + P false = 1 := by
    have h1 := P.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at h1
    exact h1
  rw [hsum, ENNReal.toReal_one]

private lemma pmfAcceptProb_eq_one_sub_not (P : PMF Bool) :
    pmfAcceptProb P = 1 - pmfAcceptProb (P.map (!·)) := by
  linarith [pmfAcceptProb_add_not P]

end InternalHelpers

/-! ### Section 9.2: Fixed-index experiment and Proposition 9.3 (`prop:membership`) -/

section Proposition93

/-- Fixed-index known-key membership experiment (`\label{prop:membership}`): samples a key
family `(A, b, s_int, e_int) ← keyGenPMF`, reveals `(A, b)` and `s_t = redModqVec q n (s_int t)`
to the adaptive bit chooser `μ`, encrypts one fresh block under `b j` with fresh coins
`(r, f, g) ← encBlockCoinsPMF`, and returns `membershipTest q n hn threshold s_t u v`. -/
def membershipExpPMF (q n k T η : ℕ) [NeZero q] [NeZero n] (hn : 1 ≤ n)
    (threshold : ℕ) (t j : Fin T) (κ : Fin n → Bool)
    (μ : PublicKey q n k T → (Fin k → NegacyclicRing q n) → Fin n → Bool) : PMF Bool :=
  (keyGenPMF q n k T η).bind fun ⟨A, b, s_int, _e_int⟩ ↦
    let s_t := redModqVec q n (s_int t)
    (encBlockCoinsPMF n k η hn).map fun ⟨r, f, g⟩ ↦
      let uv := encBlock hn A (b j) (redModqVec q n r) (redModqVec q n f) (redModq q n g)
        κ (μ (A, b) s_t)
      membershipTest q n hn threshold s_t uv.1 uv.2

/-- Definitional expansion of `membershipExpPMF`. -/
theorem membershipExpPMF_def (q n k T η : ℕ) [NeZero q] [NeZero n] (hn : 1 ≤ n)
    (threshold : ℕ) (t j : Fin T) (κ : Fin n → Bool)
    (μ : PublicKey q n k T → (Fin k → NegacyclicRing q n) → Fin n → Bool) :
    membershipExpPMF q n k T η hn threshold t j κ μ =
      (keyGenPMF q n k T η).bind fun ⟨A, b, s_int, _e_int⟩ ↦
        let s_t := redModqVec q n (s_int t)
        (encBlockCoinsPMF n k η hn).map fun ⟨r, f, g⟩ ↦
          let uv := encBlock hn A (b j) (redModqVec q n r) (redModqVec q n f) (redModq q n g)
            κ (μ (A, b) s_t)
          membershipTest q n hn threshold s_t uv.1 uv.2 := by rfl

/-- False-negative bound when `j = t` (Proposition 9.3, `\eqref{eq:fn}`): for `q = 3329`, `1 ≤ η`,
and `threshold ≤ n`, the false-negative probability is at most `rhoFnBound n k η`. -/
theorem membership_falseNegative_le (n k T η : ℕ) [NeZero n] (hn : 1 ≤ n) (hη : 1 ≤ η)
    {threshold : ℕ} (hth : threshold ≤ n) (t : Fin T) (κ : Fin n → Bool)
    (μ : PublicKey defaultQ n k T → (Fin k → NegacyclicRing defaultQ n) → Fin n → Bool) :
    pmfAcceptProb ((membershipExpPMF defaultQ n k T η hn threshold t t κ μ).map (!·)) ≤
      rhoFnBound n k η := by
  let errBad :
      (Fin k → NegacyclicIntRing n) × (Fin k → NegacyclicIntRing n) ×
        (Fin k → NegacyclicIntRing n) × (Fin k → NegacyclicIntRing n) ×
        NegacyclicIntRing n → Bool :=
    fun samp ↦ decide (∃ c : Fin n, 417 ≤ |(intCoeffEquiv n hn
      (unreducedError samp.1 samp.2.1 samp.2.2.1 samp.2.2.2.1 samp.2.2.2.2) c : ℝ)|)
  have hstep1 : (membershipExpPMF defaultQ n k T η hn threshold t t κ μ false) ≤
      ((keyGenPMF defaultQ n k T η).bind fun ⟨_A, _b, s_int, e_int⟩ ↦
        (encBlockCoinsPMF n k η hn).map fun ⟨r, f, g⟩ ↦
          errBad (s_int t, e_int t, r, f, g)) true := by
    rw [membershipExpPMF_def, keyGenPMF_def]
    simp only [PMF.bind_map, PMF.bind_bind]
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun A ↦ mul_right_mono ?_
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun s_int ↦ mul_right_mono ?_
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun e_int ↦ mul_right_mono ?_
    refine pmf_le_of_false_imp_true _ _ _ fun ⟨r, f, g⟩ _ hfalse ↦ ?_
    dsimp only [errBad]
    rw [decide_eq_true_eq]
    by_contra hnot
    push Not at hnot
    have htrue := membershipTest_encBlock_eq_true_of_margin hn hth A
      (A *ᵥ redModqVec defaultQ n (s_int t) + redModqVec defaultQ n (e_int t))
      (s_int t) (e_int t) r f g κ
      (μ (A, fun t'' : Fin T ↦
        A *ᵥ redModqVec defaultQ n (s_int t'') + redModqVec defaultQ n (e_int t''))
        (redModqVec defaultQ n (s_int t)))
      rfl hnot
    dsimp only at hfalse htrue
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  have hmarg : ((keyGenPMF defaultQ n k T η).bind fun ⟨_A, _b, s_int, e_int⟩ ↦
      (encBlockCoinsPMF n k η hn).map fun ⟨r, f, g⟩ ↦ errBad (s_int t, e_int t, r, f, g)) =
      (averagedBlockSamplePMF n k η hn).map errBad := by
    rw [keyGenPMF_def, averagedBlockSamplePMF_def]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [PMF.bind_const]
    have hs : ((finPiPMF fun _ : Fin T ↦ cbdVecPMF n k η hn).map (fun s_int ↦ s_int t)).bind
          (fun s_t ↦
            ((finPiPMF fun _ : Fin T ↦ cbdVecPMF n k η hn).map (fun e_int ↦ e_int t)).bind
              fun e_t ↦ (encBlockCoinsPMF n k η hn).map fun coins ↦
                errBad (s_t, e_t, coins.1, coins.2.1, coins.2.2)) =
        (finPiPMF fun _ : Fin T ↦ cbdVecPMF n k η hn).bind fun s_int ↦
          (finPiPMF fun _ : Fin T ↦ cbdVecPMF n k η hn).bind fun e_int ↦
            (encBlockCoinsPMF n k η hn).map fun coins ↦
              errBad (s_int t, e_int t, coins.1, coins.2.1, coins.2.2) := by
      simp_rw [PMF.bind_map, Function.comp_def]
    rw [← hs, finPiPMF_map_eval]
  rw [pmfAcceptProb_not]
  have hreal : (membershipExpPMF defaultQ n k T η hn threshold t t κ μ false).toReal ≤
      ((averagedBlockSamplePMF n k η hn).map errBad true).toReal := by
    rw [← hmarg]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hstep1
  refine hreal.trans ?_
  have hmeas : ((averagedBlockSamplePMF n k η hn).map errBad true).toReal =
      (averagedBlockSamplePMF n k η hn).toMeasure.real
        (⋃ c : Fin n, {samp | (417 : ℝ) ≤ |(intCoeffEquiv n hn
          (unreducedError samp.1 samp.2.1 samp.2.2.1 samp.2.2.2.1 samp.2.2.2.2) c : ℝ)|}) := by
    have hset : (⋃ c : Fin n, {samp : (Fin k → NegacyclicIntRing n) ×
        (Fin k → NegacyclicIntRing n) × (Fin k → NegacyclicIntRing n) ×
        (Fin k → NegacyclicIntRing n) × NegacyclicIntRing n | (417 : ℝ) ≤ |(intCoeffEquiv n hn
          (unreducedError samp.1 samp.2.1 samp.2.2.1 samp.2.2.2.1 samp.2.2.2.2) c : ℝ)|}) =
        errBad ⁻¹' {true} := by
      ext samp; simp [errBad]
    rw [hset, Measure.real, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      PMF.toMeasure_map errBad _ Measurable.of_discrete,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton true)]
  rw [hmeas]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (Finset.sum_le_sum fun c _ ↦
    averagedError_bernstein hn hη c (a := (417 : ℝ)) (by norm_num)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, rhoFnBound_def]
  ring

/-- Default-parameter specialization of `membership_falseNegative_le` (`\eqref{eq:fn}`). -/
theorem membership_falseNegative_default (k T : ℕ) (t : Fin T) (κ : Fin defaultN → Bool)
    (μ : PublicKey defaultQ defaultN k T →
      (Fin k → NegacyclicRing defaultQ defaultN) → Fin defaultN → Bool) :
    pmfAcceptProb ((membershipExpPMF defaultQ defaultN k T defaultEta (by decide)
      defaultMembershipThreshold t t κ μ).map (!·)) ≤
      rhoFnBound defaultN k defaultEta :=
  membership_falseNegative_le defaultN k T defaultEta (by decide) (by decide) (by decide) t κ μ

/-- Specializing further to `k = 3` matches `rhoFnDefault < 10 ^ (-15 : ℤ)`. -/
theorem membership_falseNegative_default_lt (T : ℕ) (t : Fin T) (κ : Fin defaultN → Bool)
    (μ : PublicKey defaultQ defaultN defaultK T →
      (Fin defaultK → NegacyclicRing defaultQ defaultN) → Fin defaultN → Bool) :
    pmfAcceptProb ((membershipExpPMF defaultQ defaultN defaultK T defaultEta (by decide)
      defaultMembershipThreshold t t κ μ).map (!·)) < (10 : ℝ) ^ (-15 : ℤ) :=
  (membership_falseNegative_default defaultK T t κ μ).trans_lt
    (by rw [rhoFnBound_default]; exact rhoFnDefault_lt)

/-- Step-1 `(k, k)`-Module-LWE distinguisher for Proposition 9.3 (`j ≠ t`): plants challenge
`(A, y)` at `b j` while generating `s_t, b_t` and all other public vectors honestly. -/
def memStep1Dist (q n k T η : ℕ) [NeZero n] (hn : 1 ≤ n)
    (threshold : ℕ) (t j : Fin T) (κ : Fin n → Bool)
    (μ : PublicKey q n k T → (Fin k → NegacyclicRing q n) → Fin n → Bool)
    (samp : MlweSample q n k k) : PMF Bool :=
  (cbdVecPMF n k η hn).bind fun s_t_int ↦
    (cbdVecPMF n k η hn).bind fun e_t_int ↦
      let s_t := redModqVec q n s_t_int
      let b_t := samp.1 *ᵥ s_t + redModqVec q n e_t_int
      (finPiPMF (Function.update
        (Function.update (fun _ : Fin T ↦ pkSingleVecPMF q n k η samp.1) t (PMF.pure b_t))
        j (PMF.pure samp.2))).bind fun b ↦
        (encBlockCoinsPMF n k η hn).map fun ⟨r, f, g⟩ ↦
          let uv := encBlock hn samp.1 (b j) (redModqVec q n r) (redModqVec q n f)
            (redModq q n g) κ (μ (samp.1, b) s_t)
          membershipTest q n hn threshold s_t uv.1 uv.2

/-- Definitional expansion of `memStep1Dist`. -/
theorem memStep1Dist_def (q n k T η : ℕ) [NeZero n] (hn : 1 ≤ n)
    (threshold : ℕ) (t j : Fin T) (κ : Fin n → Bool)
    (μ : PublicKey q n k T → (Fin k → NegacyclicRing q n) → Fin n → Bool)
    (samp : MlweSample q n k k) :
    memStep1Dist q n k T η hn threshold t j κ μ samp =
      (cbdVecPMF n k η hn).bind fun s_t_int ↦
        (cbdVecPMF n k η hn).bind fun e_t_int ↦
          let s_t := redModqVec q n s_t_int
          let b_t := samp.1 *ᵥ s_t + redModqVec q n e_t_int
          (finPiPMF (Function.update
            (Function.update (fun _ : Fin T ↦ pkSingleVecPMF q n k η samp.1) t (PMF.pure b_t))
            j (PMF.pure samp.2))).bind fun b ↦
            (encBlockCoinsPMF n k η hn).map fun ⟨r, f, g⟩ ↦
              let uv := encBlock hn samp.1 (b j) (redModqVec q n r) (redModqVec q n f)
                (redModq q n g) κ (μ (samp.1, b) s_t)
              membershipTest q n hn threshold s_t uv.1 uv.2 := by rfl

/-- Hybrid 1 for `j ≠ t`: `b j` is replaced by a uniform vector while `s_t, b_t` and all `b_{t'}`
(`t' ≠ j`) and the fresh encryption at `j` remain honest (Proposition 9.3 proof). -/
def memHybrid1 (q n k T η : ℕ) [NeZero q] [NeZero n] (hn : 1 ≤ n)
    (threshold : ℕ) (t j : Fin T) (κ : Fin n → Bool)
    (μ : PublicKey q n k T → (Fin k → NegacyclicRing q n) → Fin n → Bool) : PMF Bool :=
  (uniformPMF (Matrix (Fin k) (Fin k) (NegacyclicRing q n))).bind fun A ↦
    (uniformPMF (Fin k → NegacyclicRing q n)).bind fun b_j ↦
      (cbdVecPMF n k η hn).bind fun s_t_int ↦
        (cbdVecPMF n k η hn).bind fun e_t_int ↦
          let s_t := redModqVec q n s_t_int
          let b_t := A *ᵥ s_t + redModqVec q n e_t_int
          (finPiPMF (Function.update
            (Function.update (fun _ : Fin T ↦ pkSingleVecPMF q n k η A) t (PMF.pure b_t))
            j (PMF.pure b_j))).bind fun b ↦
            (encBlockCoinsPMF n k η hn).map fun ⟨r, f, g⟩ ↦
              let uv := encBlock hn A (b j) (redModqVec q n r) (redModqVec q n f)
                (redModq q n g) κ (μ (A, b) s_t)
              membershipTest q n hn threshold s_t uv.1 uv.2

/-- Definitional expansion of `memHybrid1`. -/
theorem memHybrid1_def (q n k T η : ℕ) [NeZero q] [NeZero n] (hn : 1 ≤ n)
    (threshold : ℕ) (t j : Fin T) (κ : Fin n → Bool)
    (μ : PublicKey q n k T → (Fin k → NegacyclicRing q n) → Fin n → Bool) :
    memHybrid1 q n k T η hn threshold t j κ μ =
      (uniformPMF (Matrix (Fin k) (Fin k) (NegacyclicRing q n))).bind fun A ↦
        (uniformPMF (Fin k → NegacyclicRing q n)).bind fun b_j ↦
          (cbdVecPMF n k η hn).bind fun s_t_int ↦
            (cbdVecPMF n k η hn).bind fun e_t_int ↦
              let s_t := redModqVec q n s_t_int
              let b_t := A *ᵥ s_t + redModqVec q n e_t_int
              (finPiPMF (Function.update
                (Function.update (fun _ : Fin T ↦ pkSingleVecPMF q n k η A) t (PMF.pure b_t))
                j (PMF.pure b_j))).bind fun b ↦
                (encBlockCoinsPMF n k η hn).map fun ⟨r, f, g⟩ ↦
                  let uv := encBlock hn A (b j) (redModqVec q n r) (redModqVec q n f)
                    (redModq q n g) κ (μ (A, b) s_t)
                  membershipTest q n hn threshold s_t uv.1 uv.2 := by rfl

/-- Step-2 `(k + 1, k)`-Module-LWE distinguisher for Proposition 9.3 (`j ≠ t`): embeds a
`(k + 1) × k` challenge `(M, z)` with `A = (M_top)ᵀ` and `b_j = M_last`, generates `(s_t, b_t)`
and `b_{t'}` honestly using `A`, and uses `z` as `(u, v₀)` shifted by `Δ(μ ⊕ κ)`. -/
def memStep2Dist (q n k T η : ℕ) [NeZero n] (hn : 1 ≤ n)
    (threshold : ℕ) (t j : Fin T) (κ : Fin n → Bool)
    (μ : PublicKey q n k T → (Fin k → NegacyclicRing q n) → Fin n → Bool)
    (samp : MlweSample q n (k + 1) k) : PMF Bool :=
  let A : Matrix (Fin k) (Fin k) (NegacyclicRing q n) := (samp.1.submatrix Fin.castSucc id)ᵀ
  let b_j : Fin k → NegacyclicRing q n := fun c ↦ samp.1 (Fin.last k) c
  let u : Fin k → NegacyclicRing q n := fun i ↦ samp.2 i.castSucc
  let v₀ : NegacyclicRing q n := samp.2 (Fin.last k)
  (cbdVecPMF n k η hn).bind fun s_t_int ↦
    (cbdVecPMF n k η hn).bind fun e_t_int ↦
      let s_t := redModqVec q n s_t_int
      let b_t := A *ᵥ s_t + redModqVec q n e_t_int
      (finPiPMF (Function.update
        (Function.update (fun _ : Fin T ↦ pkSingleVecPMF q n k η A) t (PMF.pure b_t))
        j (PMF.pure b_j))).map fun b ↦
        let v := v₀ + encodeBitPoly q n hn fun idx ↦ xor (μ (A, b) s_t idx) (κ idx)
        membershipTest q n hn threshold s_t u v

/-- Definitional expansion of `memStep2Dist`. -/
theorem memStep2Dist_def (q n k T η : ℕ) [NeZero n] (hn : 1 ≤ n)
    (threshold : ℕ) (t j : Fin T) (κ : Fin n → Bool)
    (μ : PublicKey q n k T → (Fin k → NegacyclicRing q n) → Fin n → Bool)
    (samp : MlweSample q n (k + 1) k) :
    memStep2Dist q n k T η hn threshold t j κ μ samp =
      let A : Matrix (Fin k) (Fin k) (NegacyclicRing q n) := (samp.1.submatrix Fin.castSucc id)ᵀ
      let b_j : Fin k → NegacyclicRing q n := fun c ↦ samp.1 (Fin.last k) c
      let u : Fin k → NegacyclicRing q n := fun i ↦ samp.2 i.castSucc
      let v₀ : NegacyclicRing q n := samp.2 (Fin.last k)
      (cbdVecPMF n k η hn).bind fun s_t_int ↦
        (cbdVecPMF n k η hn).bind fun e_t_int ↦
          let s_t := redModqVec q n s_t_int
          let b_t := A *ᵥ s_t + redModqVec q n e_t_int
          (finPiPMF (Function.update
            (Function.update (fun _ : Fin T ↦ pkSingleVecPMF q n k η A) t (PMF.pure b_t))
            j (PMF.pure b_j))).map fun b ↦
            let v := v₀ + encodeBitPoly q n hn fun idx ↦ xor (μ (A, b) s_t idx) (κ idx)
            membershipTest q n hn threshold s_t u v := by rfl

/-- Hybrid 2 (uniform ciphertext pair) for `j ≠ t`: `(u, v)` is uniform and independent of
`(A, b, s_t)` (Proposition 9.3 proof). -/
def memHybrid2 (q n k T η : ℕ) [NeZero q] [NeZero n] (hn : 1 ≤ n)
    (threshold : ℕ) (t j : Fin T) : PMF Bool :=
  (uniformPMF (Matrix (Fin k) (Fin k) (NegacyclicRing q n))).bind fun A ↦
    (uniformPMF (Fin k → NegacyclicRing q n)).bind fun b_j ↦
      (cbdVecPMF n k η hn).bind fun s_t_int ↦
        (cbdVecPMF n k η hn).bind fun e_t_int ↦
          let s_t := redModqVec q n s_t_int
          let b_t := A *ᵥ s_t + redModqVec q n e_t_int
          (finPiPMF (Function.update
            (Function.update (fun _ : Fin T ↦ pkSingleVecPMF q n k η A) t (PMF.pure b_t))
            j (PMF.pure b_j))).bind fun _b ↦
            (uniformPMF (Fin k → NegacyclicRing q n)).bind fun u ↦
              (uniformPMF (NegacyclicRing q n)).map fun v ↦
                membershipTest q n hn threshold s_t u v

/-- Definitional expansion of `memHybrid2`. -/
theorem memHybrid2_def (q n k T η : ℕ) [NeZero q] [NeZero n] (hn : 1 ≤ n)
    (threshold : ℕ) (t j : Fin T) :
    memHybrid2 q n k T η hn threshold t j =
      (uniformPMF (Matrix (Fin k) (Fin k) (NegacyclicRing q n))).bind fun A ↦
        (uniformPMF (Fin k → NegacyclicRing q n)).bind fun b_j ↦
          (cbdVecPMF n k η hn).bind fun s_t_int ↦
            (cbdVecPMF n k η hn).bind fun e_t_int ↦
              let s_t := redModqVec q n s_t_int
              let b_t := A *ᵥ s_t + redModqVec q n e_t_int
              (finPiPMF (Function.update
                (Function.update (fun _ : Fin T ↦ pkSingleVecPMF q n k η A) t (PMF.pure b_t))
                j (PMF.pure b_j))).bind fun _b ↦
                (uniformPMF (Fin k → NegacyclicRing q n)).bind fun u ↦
                  (uniformPMF (NegacyclicRing q n)).map fun v ↦
                    membershipTest q n hn threshold s_t u v := by rfl

/-- On real `(k, k)`-Module-LWE samples, `memStep1Dist` reproduces `membershipExpPMF` when
`t ≠ j`. -/
theorem mlweRealPMF_bind_memStep1Dist (q n k T η : ℕ) [NeZero q] [NeZero n] (hn : 1 ≤ n)
    (threshold : ℕ) {t j : Fin T} (htj : t ≠ j) (κ : Fin n → Bool)
    (μ : PublicKey q n k T → (Fin k → NegacyclicRing q n) → Fin n → Bool) :
    (mlweRealPMF q n k k η).bind (memStep1Dist q n k T η hn threshold t j κ μ) =
      membershipExpPMF q n k T η hn threshold t j κ μ := by
  rw [mlweRealPMF_def, membershipExpPMF_def, keyGenPMF_def]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun A ↦ ?_)
  let pairCBD :=
    (cbdVecPMF n k η hn).bind fun s₀ ↦ (cbdVecPMF n k η hn).map fun e₀ ↦ (s₀, e₀)
  let φ : (Fin k → NegacyclicIntRing n) × (Fin k → NegacyclicIntRing n) →
      Fin k → NegacyclicRing q n :=
    fun se ↦ A *ᵥ redModqVec q n se.1 + redModqVec q n se.2
  have hL :
      ((cbdVecPMF n k η hn).bind fun s_j_int ↦
        (cbdVecPMF n k η hn).bind fun e_j_int ↦
          memStep1Dist q n k T η hn threshold t j κ μ
            (A, A *ᵥ redModqVec q n s_j_int + redModqVec q n e_j_int)) =
      pairCBD.bind fun se_j ↦
        pairCBD.bind fun se_t ↦
          (finPiPMF (Function.update
            (Function.update (fun _ : Fin T ↦ pkSingleVecPMF q n k η A) t (PMF.pure (φ se_t)))
            j (PMF.pure (φ se_j)))).bind fun b ↦
            (encBlockCoinsPMF n k η hn).map fun ⟨r, f, g⟩ ↦
              let uv := encBlock hn A (b j) (redModqVec q n r) (redModqVec q n f)
                (redModq q n g) κ (μ (A, b) (redModqVec q n se_t.1))
              membershipTest q n hn threshold (redModqVec q n se_t.1) uv.1 uv.2 := by
    dsimp only [pairCBD, φ]
    simp only [memStep1Dist_def, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hR :
      ((finPiPMF fun _ : Fin T ↦ cbdVecPMF n k η hn).bind fun s ↦
        (finPiPMF fun _ : Fin T ↦ cbdVecPMF n k η hn).bind fun e ↦
          (encBlockCoinsPMF n k η hn).map fun ⟨r, f, g⟩ ↦
            let uv := encBlock hn A (A *ᵥ redModqVec q n (s j) + redModqVec q n (e j))
              (redModqVec q n r) (redModqVec q n f) (redModq q n g) κ
              (μ (A, fun t' ↦ A *ᵥ redModqVec q n (s t') + redModqVec q n (e t'))
                (redModqVec q n (s t)))
            membershipTest q n hn threshold (redModqVec q n (s t)) uv.1 uv.2) =
      (finPiPMF fun _ : Fin T ↦ pairCBD).bind fun se ↦
        (encBlockCoinsPMF n k η hn).map fun ⟨r, f, g⟩ ↦
          let b := fun t' ↦ φ (se t')
          let uv := encBlock hn A (b j) (redModqVec q n r) (redModqVec q n f)
            (redModq q n g) κ (μ (A, b) (redModqVec q n (se t).1))
          membershipTest q n hn threshold (redModqVec q n (se t).1) uv.1 uv.2 := by
    have hcomp := finPiPMF_bind_map (fun _ : Fin T ↦ cbdVecPMF n k η hn)
      (fun _ : Fin T ↦ cbdVecPMF n k η hn) (fun _ s₀ e₀ ↦ (s₀, e₀))
    have hmap := congrArg (fun P ↦ P.bind fun se ↦
      (encBlockCoinsPMF n k η hn).map fun ⟨r, f, g⟩ ↦
        let b := fun t' ↦ φ (se t')
        let uv := encBlock hn A (b j) (redModqVec q n r) (redModqVec q n f)
          (redModq q n g) κ (μ (A, b) (redModqVec q n (se t).1))
        membershipTest q n hn threshold (redModqVec q n (se t).1) uv.1 uv.2) hcomp
    dsimp only [pairCBD, φ] at hmap ⊢
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def] at hmap ⊢
    exact hmap
  rw [hL, hR]
  have hsplit1 : (finPiPMF fun _ : Fin T ↦ pairCBD) =
      pairCBD.bind fun se_j ↦
        finPiPMF (Function.update (fun _ : Fin T ↦ pairCBD) j (PMF.pure se_j)) := by
    conv_lhs =>
      rw [show (fun _ : Fin T ↦ pairCBD) =
        Function.update (fun _ : Fin T ↦ pairCBD) j pairCBD by ext i; simp]
    exact (bind_finPiPMF_update_pure _ j _).symm
  rw [hsplit1]
  conv_rhs => rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun se_j ↦ ?_)
  have hsplit2 : finPiPMF (Function.update (fun _ : Fin T ↦ pairCBD) j (PMF.pure se_j)) =
      pairCBD.bind fun se_t ↦ finPiPMF (Function.update
        (Function.update (fun _ : Fin T ↦ pairCBD) j (PMF.pure se_j)) t (PMF.pure se_t)) := by
    have hupd : Function.update (fun _ : Fin T ↦ pairCBD) j (PMF.pure se_j) =
        Function.update
          (Function.update (fun _ : Fin T ↦ pairCBD) j (PMF.pure se_j)) t pairCBD := by
      ext i
      by_cases hit : i = t
      · subst hit; simp [htj]
      · simp [hit]
    conv_lhs => rw [hupd]
    exact (bind_finPiPMF_update_pure _ t _).symm
  rw [hsplit2]
  conv_rhs => rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun se_t ↦ ?_)
  let qPi := Function.update
    (Function.update (fun _ : Fin T ↦ pairCBD) j (PMF.pure se_j)) t (PMF.pure se_t)
  have hcongr : (finPiPMF qPi).bind (fun se ↦
      (encBlockCoinsPMF n k η hn).map fun ⟨r, f, g⟩ ↦
        let b := fun t' ↦ φ (se t')
        let uv := encBlock hn A (b j) (redModqVec q n r) (redModqVec q n f)
          (redModq q n g) κ (μ (A, b) (redModqVec q n (se t).1))
        membershipTest q n hn threshold (redModqVec q n (se t).1) uv.1 uv.2) =
      ((finPiPMF qPi).map fun se t' ↦ φ (se t')).bind fun b ↦
        (encBlockCoinsPMF n k η hn).map fun ⟨r, f, g⟩ ↦
          let uv := encBlock hn A (b j) (redModqVec q n r) (redModqVec q n f)
            (redModq q n g) κ (μ (A, b) (redModqVec q n se_t.1))
          membershipTest q n hn threshold (redModqVec q n se_t.1) uv.1 uv.2 := by
    rw [PMF.bind_map]
    refine pmf_bind_congr_support _ fun se hse ↦ ?_
    rw [mem_support_finPiPMF] at hse
    have hset : se t = se_t := by
      have ht := hse t
      simpa [qPi] using ht
    rw [hset]
    rfl
  rw [hcongr, finPiPMF_map_comp]
  have hsingle : pairCBD.map φ = pkSingleVecPMF q n k η A := by
    simp only [pairCBD, φ, pkSingleVecPMF_def, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.bind · _) (congrArg finPiPMF (funext fun t' ↦ ?_))
  dsimp only [qPi]
  by_cases hij : t' = j
  · subst hij
    rw [Function.update_of_ne htj.symm, Function.update_self, Function.update_self]
    simp [PMF.map]
  · by_cases hit : t' = t
    · subst hit
      rw [Function.update_self, Function.update_of_ne htj, Function.update_self]
      simp [PMF.map]
    · rw [Function.update_of_ne hit, Function.update_of_ne hij, Function.update_of_ne hij,
        Function.update_of_ne hit]
      exact hsingle.symm

/-- On uniform `(k, k)`-Module-LWE samples, `memStep1Dist` equals `memHybrid1`. -/
theorem mlweUniformPMF_bind_memStep1Dist (q n k T η : ℕ) [NeZero q] [NeZero n] (hn : 1 ≤ n)
    (threshold : ℕ) (t j : Fin T) (κ : Fin n → Bool)
    (μ : PublicKey q n k T → (Fin k → NegacyclicRing q n) → Fin n → Bool) :
    (mlweUniformPMF q n k k).bind (memStep1Dist q n k T η hn threshold t j κ μ) =
      memHybrid1 q n k T η hn threshold t j κ μ := by
  rw [mlweUniformPMF_def, memHybrid1_def]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, memStep1Dist_def]

private def mlweMatSplitEquiv (q n k : ℕ) :
    Matrix (Fin (k + 1)) (Fin k) (NegacyclicRing q n) ≃
      Matrix (Fin k) (Fin k) (NegacyclicRing q n) × (Fin k → NegacyclicRing q n) where
  toFun M := ((M.submatrix Fin.castSucc id)ᵀ, fun c ↦ M (Fin.last k) c)
  invFun Ab i c := Fin.lastCases (Ab.2 c) (fun i' ↦ Ab.1 c i') i
  left_inv M := by
    ext i c
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp
  right_inv := fun ⟨A, bj⟩ ↦ Prod.ext
    (by ext i c; dsimp [Matrix.transpose, Matrix.submatrix]; simp) (by ext c; simp)

private lemma mlweMatSplitEquiv_symm_apply (q n k : ℕ)
    (Ab : Matrix (Fin k) (Fin k) (NegacyclicRing q n) × (Fin k → NegacyclicRing q n))
    (i : Fin (k + 1)) (c : Fin k) :
    (mlweMatSplitEquiv q n k).symm Ab i c = Fin.lastCases (Ab.2 c) (fun i' ↦ Ab.1 c i') i := rfl

/-- On real `(k + 1, k)`-Module-LWE samples, `memStep2Dist` equals `memHybrid1`. -/
theorem mlweRealPMF_bind_memStep2Dist (q n k T η : ℕ) [NeZero q] [NeZero n] (hn : 1 ≤ n)
    (threshold : ℕ) (t j : Fin T) (κ : Fin n → Bool)
    (μ : PublicKey q n k T → (Fin k → NegacyclicRing q n) → Fin n → Bool) :
    (mlweRealPMF q n (k + 1) k η).bind (memStep2Dist q n k T η hn threshold t j κ μ) =
      memHybrid1 q n k T η hn threshold t j κ μ := by
  rw [mlweRealPMF_def, memHybrid1_def]
  have hmat : uniformPMF (Matrix (Fin (k + 1)) (Fin k) (NegacyclicRing q n)) =
      ((uniformPMF (Matrix (Fin k) (Fin k) (NegacyclicRing q n))).bind fun A ↦
        (uniformPMF (Fin k → NegacyclicRing q n)).map fun b_j ↦
          (mlweMatSplitEquiv q n k).symm (A, b_j)) := by
    rw [← uniformPMF_map_equiv (mlweMatSplitEquiv q n k).symm, ← uniformPMF_bind_map_prod,
      PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
  have hcbd : cbdVecPMF n (k + 1) η hn =
      (cbdVecPMF n k η hn).bind fun f ↦
        (cbdPolyPMF n η hn).map fun g ↦
          @Fin.snoc k (fun _ ↦ NegacyclicIntRing n) f g := by
    have hsplit := finPiPMF_succ_snoc (fun _ : Fin (k + 1) ↦ cbdPolyPMF n η hn)
    have hmap := congrArg (PMF.map (fun fg : (Fin k → NegacyclicIntRing n) ×
      NegacyclicIntRing n ↦ @Fin.snoc k (fun _ ↦ NegacyclicIntRing n) fg.1 fg.2)) hsplit
    rw [PMF.map_comp] at hmap
    have hid : (fun fg : (Fin k → NegacyclicIntRing n) × NegacyclicIntRing n ↦
        @Fin.snoc k (fun _ ↦ NegacyclicIntRing n) fg.1 fg.2) ∘
        (fun h ↦ (Fin.init h, h (Fin.last k))) = id := by
      ext h i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp [Fin.init_def]
    rw [hid, PMF.map_id] at hmap
    simpa [cbdVecPMF_def, PMF.map_bind, PMF.map_comp, Function.comp_def] using hmap
  rw [hmat]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun A ↦ congrArg (PMF.bind _) (funext fun b_j ↦ ?_))
  have hA : (((mlweMatSplitEquiv q n k).symm (A, b_j)).submatrix Fin.castSucc id)ᵀ = A := by
    ext i c; simp [mlweMatSplitEquiv_symm_apply]
  have hbj : (fun c ↦ ((mlweMatSplitEquiv q n k).symm (A, b_j)) (Fin.last k) c) = b_j := by
    ext c; simp [mlweMatSplitEquiv_symm_apply]
  have hmul : ∀ (r : Fin k → NegacyclicIntRing n) (h : Fin (k + 1) → NegacyclicIntRing n),
      (fun i : Fin k ↦ (((mlweMatSplitEquiv q n k).symm (A, b_j)) *ᵥ redModqVec q n r +
        redModqVec q n h) i.castSucc) =
        Aᵀ *ᵥ redModqVec q n r + redModqVec q n (Fin.init h) := fun r h ↦ by
    ext i
    simp [Matrix.mulVec, dotProduct, mlweMatSplitEquiv_symm_apply, Matrix.transpose_apply,
      Fin.init_def]
  have hlast : ∀ (r : Fin k → NegacyclicIntRing n) (h : Fin (k + 1) → NegacyclicIntRing n),
      (((mlweMatSplitEquiv q n k).symm (A, b_j)) *ᵥ redModqVec q n r + redModqVec q n h)
        (Fin.last k) =
        vecInner b_j (redModqVec q n r) + redModq q n (h (Fin.last k)) := fun r h ↦ by
    simp [Matrix.mulVec, dotProduct, vecInner_apply, mlweMatSplitEquiv_symm_apply]
  conv_lhs =>
    arg 2; ext r
    rw [hcbd, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]
  conv_lhs =>
    arg 2; ext r; arg 2; ext f; arg 2; ext g
    rw [memStep2Dist_def]
    dsimp only
    rw [hA, hbj, hmul, hlast, Fin.init_snoc, Fin.snoc_last]
  have hcomm : ∀ (r : Fin k → NegacyclicIntRing n) (f : Fin k → NegacyclicIntRing n)
      (g : NegacyclicIntRing n),
      ((cbdVecPMF n k η hn).bind fun s_t_int ↦
        (cbdVecPMF n k η hn).bind fun e_t_int ↦
          (finPiPMF (Function.update
            (Function.update (fun _ : Fin T ↦ pkSingleVecPMF q n k η A) t
              (PMF.pure (A *ᵥ redModqVec q n s_t_int + redModqVec q n e_t_int)))
            j (PMF.pure b_j))).map fun b ↦
            membershipTest q n hn threshold (redModqVec q n s_t_int)
              (Aᵀ *ᵥ redModqVec q n r + redModqVec q n f)
              (vecInner b_j (redModqVec q n r) + redModq q n g +
                encodeBitPoly q n hn fun idx ↦ xor (μ (A, b) (redModqVec q n s_t_int) idx)
                  (κ idx))) =
      ((cbdVecPMF n k η hn).bind fun s_t_int ↦
        (cbdVecPMF n k η hn).bind fun e_t_int ↦
          (finPiPMF (Function.update
            (Function.update (fun _ : Fin T ↦ pkSingleVecPMF q n k η A) t
              (PMF.pure (A *ᵥ redModqVec q n s_t_int + redModqVec q n e_t_int)))
            j (PMF.pure b_j))).map fun b ↦
            let uv := encBlock hn A (b j) (redModqVec q n r) (redModqVec q n f)
              (redModq q n g) κ (μ (A, b) (redModqVec q n s_t_int))
            membershipTest q n hn threshold (redModqVec q n s_t_int) uv.1 uv.2) := by
    intro r f g
    refine congrArg (PMF.bind _) (funext fun s_t_int ↦ congrArg (PMF.bind _) (funext fun e_t_int ↦
      pmf_map_congr_support _ fun b hb ↦ ?_))
    rw [mem_support_finPiPMF] at hb
    have hbj_eq : b j = b_j := by
      have hj := hb j
      simpa [Function.update_self] using hj
    dsimp only [encBlock_fst, encBlock_snd]
    rw [hbj_eq]
  simp_rw [hcomm]
  rw [pmf_bind_comm3 (cbdVecPMF n k η hn) (cbdVecPMF n k η hn) (cbdPolyPMF n η hn)
    (cbdVecPMF n k η hn)]
  refine congrArg (PMF.bind _) (funext fun s_t_int ↦ ?_)
  rw [pmf_bind_comm3 (cbdVecPMF n k η hn) (cbdVecPMF n k η hn) (cbdPolyPMF n η hn)
    (cbdVecPMF n k η hn)]
  refine congrArg (PMF.bind _) (funext fun e_t_int ↦ ?_)
  simp_rw [← PMF.bind_pure_comp]
  rw [pmf_bind_comm3 (cbdVecPMF n k η hn) (cbdVecPMF n k η hn) (cbdPolyPMF n η hn)
    (finPiPMF _)]
  refine congrArg (PMF.bind _) (funext fun b ↦ ?_)
  rw [encBlockCoinsPMF_def, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun r ↦ ?_)
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun f ↦ ?_)
  rw [PMF.bind_map]
  rfl

/-- On uniform `(k + 1, k)`-Module-LWE samples, `memStep2Dist` equals `memHybrid2`. -/
theorem mlweUniformPMF_bind_memStep2Dist (q n k T η : ℕ) [NeZero q] [NeZero n] (hn : 1 ≤ n)
    (threshold : ℕ) (t j : Fin T) (κ : Fin n → Bool)
    (μ : PublicKey q n k T → (Fin k → NegacyclicRing q n) → Fin n → Bool) :
    (mlweUniformPMF q n (k + 1) k).bind (memStep2Dist q n k T η hn threshold t j κ μ) =
      memHybrid2 q n k T η hn threshold t j := by
  rw [mlweUniformPMF_def, memHybrid2_def]
  have hmat : uniformPMF (Matrix (Fin (k + 1)) (Fin k) (NegacyclicRing q n)) =
      ((uniformPMF (Matrix (Fin k) (Fin k) (NegacyclicRing q n))).bind fun A ↦
        (uniformPMF (Fin k → NegacyclicRing q n)).map fun b_j ↦
          (mlweMatSplitEquiv q n k).symm (A, b_j)) := by
    rw [← uniformPMF_map_equiv (mlweMatSplitEquiv q n k).symm, ← uniformPMF_bind_map_prod,
      PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
  have hvec : uniformPMF (Fin (k + 1) → NegacyclicRing q n) =
      ((uniformPMF (Fin k → NegacyclicRing q n)).bind fun u ↦
        (uniformPMF (NegacyclicRing q n)).map fun v₀ ↦
          @Fin.snoc k (fun _ ↦ NegacyclicRing q n) u v₀) := by
    have hsplit := finPiPMF_succ_snoc (fun _ : Fin (k + 1) ↦ uniformPMF (NegacyclicRing q n))
    have hmap := congrArg (PMF.map (fun uv : (Fin k → NegacyclicRing q n) ×
      NegacyclicRing q n ↦ @Fin.snoc k (fun _ ↦ NegacyclicRing q n) uv.1 uv.2)) hsplit
    rw [PMF.map_comp] at hmap
    have hid : (fun uv : (Fin k → NegacyclicRing q n) × NegacyclicRing q n ↦
        @Fin.snoc k (fun _ ↦ NegacyclicRing q n) uv.1 uv.2) ∘
        (fun h ↦ (Fin.init h, h (Fin.last k))) = id := by
      ext h i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp [Fin.init_def]
    rw [hid, PMF.map_id, finPiPMF_uniformPMF, finPiPMF_uniformPMF] at hmap
    simpa [PMF.map_bind, PMF.map_comp, Function.comp_def] using hmap
  rw [hmat]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun A ↦ congrArg (PMF.bind _) (funext fun b_j ↦ ?_))
  have hA : (((mlweMatSplitEquiv q n k).symm (A, b_j)).submatrix Fin.castSucc id)ᵀ = A := by
    ext i c; simp [mlweMatSplitEquiv_symm_apply]
  have hbj : (fun c ↦ ((mlweMatSplitEquiv q n k).symm (A, b_j)) (Fin.last k) c) = b_j := by
    ext c; simp [mlweMatSplitEquiv_symm_apply]
  rw [hvec, PMF.bind_bind]
  simp_rw [PMF.bind_map, Function.comp_def, memStep2Dist_def, hA, hbj,
    @Fin.snoc_castSucc k (fun _ ↦ NegacyclicRing q n),
    @Fin.snoc_last k (fun _ ↦ NegacyclicRing q n)]
  simp_rw [← PMF.bind_pure_comp]
  rw [pmf_bind_comm2 (uniformPMF (Fin k → NegacyclicRing q n)) (uniformPMF (NegacyclicRing q n))
    (cbdVecPMF n k η hn)]
  refine congrArg (PMF.bind _) (funext fun s_t_int ↦ ?_)
  rw [pmf_bind_comm2 (uniformPMF (Fin k → NegacyclicRing q n)) (uniformPMF (NegacyclicRing q n))
    (cbdVecPMF n k η hn)]
  refine congrArg (PMF.bind _) (funext fun e_t_int ↦ ?_)
  rw [pmf_bind_comm2 (uniformPMF (Fin k → NegacyclicRing q n)) (uniformPMF (NegacyclicRing q n))
    (finPiPMF _)]
  refine congrArg (PMF.bind _) (funext fun b_1 ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun u ↦ ?_)
  have hshift := uniformPMF_map_equiv
    (Equiv.addRight (encodeBitPoly q n hn fun idx ↦ xor (μ (A, b_1) (redModqVec q n s_t_int) idx)
      (κ idx)))
  have hinner : ((uniformPMF (NegacyclicRing q n)).map (Equiv.addRight
      (encodeBitPoly q n hn fun idx ↦ xor (μ (A, b_1) (redModqVec q n s_t_int) idx) (κ idx)))).map
      (fun v ↦ membershipTest q n hn threshold (redModqVec q n s_t_int) u v) =
      (uniformPMF (NegacyclicRing q n)).map
        (fun v ↦ membershipTest q n hn threshold (redModqVec q n s_t_int) u v) := by
    rw [hshift]
  rw [PMF.map_comp, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp] at hinner
  exact hinner

/-- In `memHybrid2`, `v - ⟨s_t, u⟩` is uniformly distributed in `R_q`, so its `coeffEquiv`
coefficients are uniform in `Fin n → ZMod q` (Proposition 9.3 proof). -/
theorem memHybrid2_eq_uniform_coeffTest (q n k T η : ℕ) [NeZero q] [NeZero n] (hn : 1 ≤ n)
    (threshold : ℕ) (t j : Fin T) :
    memHybrid2 q n k T η hn threshold t j =
      (uniformPMF (Fin n → ZMod q)).map fun x ↦
        decide (threshold ≤ (Finset.univ.filter fun c : Fin n ↦ isNearZeroOrDelta q (x c)).card) :=
  by
  rw [memHybrid2_def]
  have hinner : ∀ (s_t : Fin k → NegacyclicRing q n),
      ((uniformPMF (Fin k → NegacyclicRing q n)).bind fun u ↦
        (uniformPMF (NegacyclicRing q n)).map fun v ↦
          membershipTest q n hn threshold s_t u v) =
      (uniformPMF (Fin n → ZMod q)).map fun x ↦
        decide (threshold ≤
          (Finset.univ.filter fun c : Fin n ↦ isNearZeroOrDelta q (x c)).card) := fun s_t ↦ by
    have hshift : ∀ u : Fin k → NegacyclicRing q n,
        ((uniformPMF (NegacyclicRing q n)).map fun v ↦
          membershipTest q n hn threshold s_t u v) =
        (uniformPMF (NegacyclicRing q n)).map fun w ↦
          decide (threshold ≤
            (Finset.univ.filter fun c : Fin n ↦
              isNearZeroOrDelta q (coeffEquiv q n hn w c)).card) := fun u ↦ by
      have heq := uniformPMF_map_equiv (Equiv.addRight (-vecInner s_t u))
      have hmap : ((uniformPMF (NegacyclicRing q n)).map (Equiv.addRight (-vecInner s_t u))).map
          (fun w ↦ decide (threshold ≤
            (Finset.univ.filter fun c : Fin n ↦
              isNearZeroOrDelta q (coeffEquiv q n hn w c)).card)) =
          (uniformPMF (NegacyclicRing q n)).map (fun w ↦ decide (threshold ≤
            (Finset.univ.filter fun c : Fin n ↦
              isNearZeroOrDelta q (coeffEquiv q n hn w c)).card)) := by rw [heq]
      rw [← hmap, PMF.map_comp]
      refine congrArg (fun f ↦ (uniformPMF (NegacyclicRing q n)).map f) (funext fun v ↦ ?_)
      simp only [Function.comp_def, membershipTest_def, membershipCount_def, sub_eq_add_neg]
      rfl
    simp_rw [hshift, PMF.bind_const]
    rw [← uniformPMF_map_equiv (coeffEquiv q n hn).toEquiv, PMF.map_comp]
    rfl
  simp_rw [hinner, PMF.bind_const]

/-- Acceptance probability of `memHybrid2` equals the exact binomial tail `rhoFpTail q n
threshold` (`\eqref{eq:fp}` proof). -/
theorem pmfAcceptProb_memHybrid2 (q n k T η : ℕ) [NeZero q] [NeZero n] (hn : 1 ≤ n)
    (threshold : ℕ) (t j : Fin T) :
    pmfAcceptProb (memHybrid2 q n k T η hn threshold t j) = rhoFpTail q n threshold := by
  classical
  rw [memHybrid2_eq_uniform_coeffTest]
  let S : Finset (ZMod q) := Finset.univ.filter fun z ↦ isNearZeroOrDelta q z = true
  let cnt : (Fin n → ZMod q) → ℕ :=
    fun x ↦ (Finset.univ.filter fun c : Fin n ↦ x c ∈ S).card
  have hcnt : ∀ x : Fin n → ZMod q,
      (Finset.univ.filter fun c : Fin n ↦ isNearZeroOrDelta q (x c)).card = cnt x := fun x ↦ by
    congr 1; ext c; simp [S]
  have hmap : pmfAcceptProb ((uniformPMF (Fin n → ZMod q)).map fun x ↦
      decide (threshold ≤ (Finset.univ.filter fun c : Fin n ↦ isNearZeroOrDelta q (x c)).card)) =
      pmfAcceptProb ((uniformPMF (Fin n → ZMod q)).bind fun x ↦
        PMF.pure (decide (threshold ≤ cnt x))) := by
    simp only [hcnt]; rfl
  rw [hmap, pmfAcceptProb_uniformPMF_bind]
  simp_rw [pmfAcceptProb_pure]
  have hsum : (∑ x : Fin n → ZMod q, (if decide (threshold ≤ cnt x) = true then (1 : ℝ) else 0)) =
      ((Finset.univ.filter fun x : Fin n → ZMod q ↦ threshold ≤ cnt x).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases h : threshold ≤ cnt x <;> simp [h]
  rw [hsum]
  have hpart : (Finset.univ.filter fun x : Fin n → ZMod q ↦ threshold ≤ cnt x) =
      (Finset.Icc threshold n).biUnion fun a ↦
        Finset.univ.filter fun x : Fin n → ZMod q ↦ cnt x = a := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨cnt x, ⟨h, (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ha.1
  have hdisj : Set.PairwiseDisjoint (Finset.Icc threshold n : Set ℕ)
      (fun a ↦ Finset.univ.filter fun x : Fin n → ZMod q ↦ cnt x = a) := by
    intro a₁ _ a₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)
  have hfib : ∀ a ∈ Finset.Icc threshold n,
      (Finset.univ.filter fun x : Fin n → ZMod q ↦ cnt x = a).card =
        Nat.choose n a * S.card ^ a * (q - S.card) ^ (n - a) := fun a ha ↦ by
    rw [Finset.mem_Icc] at ha
    have hsub : (Finset.univ.filter fun x : Fin n → ZMod q ↦ cnt x = a) =
        (Finset.powersetCard a (Finset.univ : Finset (Fin n))).biUnion
          fun A ↦ Fintype.piFinset fun c ↦ if c ∈ A then S else Sᶜ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_univ,
        true_and, Finset.subset_univ, Fintype.mem_piFinset]
      constructor
      · intro hcnt_eq
        refine ⟨Finset.univ.filter (fun c : Fin n ↦ x c ∈ S), hcnt_eq, fun c ↦ ?_⟩
        by_cases hc : x c ∈ S <;> simp [hc]
      · rintro ⟨A, hA, hxA⟩
        have heq : (Finset.univ.filter fun c : Fin n ↦ x c ∈ S) = A := by
          ext c
          rw [Finset.mem_filter]
          simp only [Finset.mem_univ, true_and]
          have hxc := hxA c
          by_cases hc : c ∈ A
          · simp only [hc, ↓reduceIte] at hxc
            exact ⟨fun _ ↦ hc, fun _ ↦ hxc⟩
          · simp only [hc, ↓reduceIte] at hxc
            exact ⟨fun h ↦ absurd h (Finset.mem_compl.1 hxc), fun h ↦ absurd h hc⟩
        change (Finset.univ.filter fun c : Fin n ↦ x c ∈ S).card = a
        rw [heq, hA]
    have hdisjA : Set.PairwiseDisjoint
        (Finset.powersetCard a (Finset.univ : Finset (Fin n)) : Set (Finset (Fin n)))
        (fun A ↦ Fintype.piFinset fun c ↦ if c ∈ A then S else Sᶜ) := by
      intro A₁ _ A₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Fintype.mem_piFinset] at hx₁ hx₂
      apply hne; ext c
      have h1 := hx₁ c; have h2 := hx₂ c
      by_cases hc₁ : c ∈ A₁ <;> by_cases hc₂ : c ∈ A₂
      · simp only [hc₁, hc₂]
      · simp only [hc₁, ↓reduceIte] at h1
        simp only [hc₂, ↓reduceIte] at h2
        exact absurd h1 (Finset.mem_compl.1 h2)
      · simp only [hc₁, ↓reduceIte] at h1
        simp only [hc₂, ↓reduceIte] at h2
        exact absurd h2 (Finset.mem_compl.1 h1)
      · simp only [hc₁, hc₂]
    rw [hsub, Finset.card_biUnion hdisjA]
    have hpiece : ∀ A ∈ Finset.powersetCard a (Finset.univ : Finset (Fin n)),
        (Fintype.piFinset fun c ↦ if c ∈ A then S else Sᶜ).card =
          S.card ^ a * (q - S.card) ^ (n - a) := fun A hA ↦ by
      rw [Finset.mem_powersetCard] at hA
      rw [Fintype.card_piFinset]
      have hprod : (∏ c : Fin n, (if c ∈ A then S else Sᶜ).card) =
          (∏ _c ∈ A, S.card) * (∏ _c ∈ Aᶜ, Sᶜ.card) := by
        rw [← Finset.prod_mul_prod_compl A (fun c ↦ (if c ∈ A then S else Sᶜ).card)]
        congr 1
        · exact Finset.prod_congr rfl fun c hc ↦ by simp only [hc, ↓reduceIte]
        · exact Finset.prod_congr rfl fun c hc ↦ by
            have hnc : c ∉ A := Finset.mem_compl.1 hc
            simp only [hnc, ↓reduceIte]
      rw [hprod, Finset.prod_const, Finset.prod_const, hA.2, Finset.card_compl,
        Finset.card_compl, Fintype.card_fin, hA.2, ZMod.card]
    rw [Finset.sum_congr rfl hpiece, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Nat.mul_assoc]
  rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.mul_sum, rhoFpTail_def]
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [hfib a ha]
  push_cast
  have hle : a ≤ n := (Finset.mem_Icc.1 ha).2
  have hqpow : (q : ℝ) ^ n = (q : ℝ) ^ a * (q : ℝ) ^ (n - a) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hqpos : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  change ((q : ℝ) ^ n)⁻¹ *
      ((Nat.choose n a : ℝ) * (S.card : ℝ) ^ a * ((q - S.card : ℕ) : ℝ) ^ (n - a)) =
    (Nat.choose n a : ℝ) * ((S.card : ℝ) / (q : ℝ)) ^ a *
      (((q - S.card : ℕ) : ℝ) / (q : ℝ)) ^ (n - a)
  rw [hqpow, div_pow, div_pow]
  field_simp

/-- False-positive bound when `j ≠ t` (Proposition 9.3, `\eqref{eq:fp}`):
`Pr[false positive] ≤ rhoFpTail q n threshold + mlweDistAdv memStep1Dist +
mlweDistAdv memStep2Dist`. -/
theorem membership_falsePositive_le (q n k T η : ℕ) [NeZero q] [NeZero n] (hn : 1 ≤ n)
    (threshold : ℕ) {t j : Fin T} (htj : t ≠ j) (κ : Fin n → Bool)
    (μ : PublicKey q n k T → (Fin k → NegacyclicRing q n) → Fin n → Bool) :
    pmfAcceptProb (membershipExpPMF q n k T η hn threshold t j κ μ) ≤
      rhoFpTail q n threshold +
        mlweDistAdv q n k k η (memStep1Dist q n k T η hn threshold t j κ μ) +
        mlweDistAdv q n (k + 1) k η (memStep2Dist q n k T η hn threshold t j κ μ) := by
  have h1 : pmfAcceptProb (membershipExpPMF q n k T η hn threshold t j κ μ) ≤
      pmfAcceptProb (memHybrid1 q n k T η hn threshold t j κ μ) +
        mlweDistAdv q n k k η (memStep1Dist q n k T η hn threshold t j κ μ) := by
    rw [← mlweRealPMF_bind_memStep1Dist q n k T η hn threshold htj κ μ,
      ← mlweUniformPMF_bind_memStep1Dist q n k T η hn threshold t j κ μ, mlweDistAdv_def]
    exact pmfAcceptProb_le_add_pmfDistAdv _ _ _
  have h2 : pmfAcceptProb (memHybrid1 q n k T η hn threshold t j κ μ) ≤
      rhoFpTail q n threshold +
        mlweDistAdv q n (k + 1) k η (memStep2Dist q n k T η hn threshold t j κ μ) := by
    rw [← mlweRealPMF_bind_memStep2Dist q n k T η hn threshold t j κ μ,
      ← pmfAcceptProb_memHybrid2 q n k T η hn threshold t j,
      ← mlweUniformPMF_bind_memStep2Dist q n k T η hn threshold t j κ μ, mlweDistAdv_def]
    exact pmfAcceptProb_le_add_pmfDistAdv _ _ _
  linarith

/-- Default-parameter false-positive bound with `(k, k)`- and `(k+1, k)`-Module-LWE distinguisher
families `𝒟₁` and `𝒟₂` (`\eqref{eq:fp}`). -/
theorem membership_falsePositive_default (k T : ℕ) {t j : Fin T} (htj : t ≠ j)
    (κ : Fin defaultN → Bool)
    (μ : PublicKey defaultQ defaultN k T →
      (Fin k → NegacyclicRing defaultQ defaultN) → Fin defaultN → Bool)
    {𝒟₁ : Set (MlweSample defaultQ defaultN k k → PMF Bool)}
    {𝒟₂ : Set (MlweSample defaultQ defaultN (k + 1) k → PMF Bool)}
    (h𝒟₁ : memStep1Dist defaultQ defaultN k T defaultEta (by decide)
      defaultMembershipThreshold t j κ μ ∈ 𝒟₁)
    (h𝒟₂ : memStep2Dist defaultQ defaultN k T defaultEta (by decide)
      defaultMembershipThreshold t j κ μ ∈ 𝒟₂) :
    pmfAcceptProb (membershipExpPMF defaultQ defaultN k T defaultEta (by decide)
        defaultMembershipThreshold t j κ μ) ≤
      rhoFpDefault +
        mlweAdv defaultQ defaultN k k defaultEta 𝒟₁ +
        mlweAdv defaultQ defaultN (k + 1) k defaultEta 𝒟₂ := by
  have h := membership_falsePositive_le defaultQ defaultN k T defaultEta (by decide)
    defaultMembershipThreshold htj κ μ
  rw [rhoFpTail_default] at h
  have hε₁ := mlweDistAdv_le_mlweAdv defaultQ defaultN k k defaultEta h𝒟₁
  have hε₂ := mlweDistAdv_le_mlweAdv defaultQ defaultN (k + 1) k defaultEta h𝒟₂
  linarith

/-- **Proposition 9.3 (Fixed-index membership distinguishing gap, `\label{prop:membership}`)**:
at default parameters `(q = 3329, n = 256, η = 2, threshold = 192)` and independent indices
`t ≠ j`, the distinguishing gap `Pr[accept | j = t] - Pr[accept | j ≠ t]` is at least
`1 - rhoFnBound defaultN k defaultEta - rhoFpDefault - ε₁ - ε₂` (concrete `mlweDistAdv` form). -/
theorem proposition_9_3_distinguishing_gap (k T : ℕ) {t j : Fin T} (htj : t ≠ j)
    (κ : Fin defaultN → Bool)
    (μ : PublicKey defaultQ defaultN k T →
      (Fin k → NegacyclicRing defaultQ defaultN) → Fin defaultN → Bool) :
    1 - rhoFnBound defaultN k defaultEta - rhoFpDefault -
        mlweDistAdv defaultQ defaultN k k defaultEta
          (memStep1Dist defaultQ defaultN k T defaultEta (by decide)
            defaultMembershipThreshold t j κ μ) -
        mlweDistAdv defaultQ defaultN (k + 1) k defaultEta
          (memStep2Dist defaultQ defaultN k T defaultEta (by decide)
            defaultMembershipThreshold t j κ μ) ≤
      pmfAcceptProb (membershipExpPMF defaultQ defaultN k T defaultEta (by decide)
        defaultMembershipThreshold t t κ μ) -
      pmfAcceptProb (membershipExpPMF defaultQ defaultN k T defaultEta (by decide)
        defaultMembershipThreshold t j κ μ) := by
  have hfn := membership_falseNegative_default k T t κ μ
  have hfp := membership_falsePositive_le defaultQ defaultN k T defaultEta (by decide)
    defaultMembershipThreshold htj κ μ
  rw [rhoFpTail_default] at hfp
  rw [pmfAcceptProb_eq_one_sub_not]
  linarith

/-- Distinguisher-family version of Proposition 9.3 at `(q = 3329, n = 256, k = 3, η = 2,
threshold = 192)`: distinguishing gap `≥ 1 - rhoFnDefault - rhoFpDefault - ε₁ - ε₂`. -/
theorem proposition_9_3_distinguishing_gap_adv (T : ℕ) {t j : Fin T} (htj : t ≠ j)
    (κ : Fin defaultN → Bool)
    (μ : PublicKey defaultQ defaultN defaultK T →
      (Fin defaultK → NegacyclicRing defaultQ defaultN) → Fin defaultN → Bool)
    {𝒟₁ : Set (MlweSample defaultQ defaultN defaultK defaultK → PMF Bool)}
    {𝒟₂ : Set (MlweSample defaultQ defaultN (defaultK + 1) defaultK → PMF Bool)}
    (h𝒟₁ : memStep1Dist defaultQ defaultN defaultK T defaultEta (by decide)
      defaultMembershipThreshold t j κ μ ∈ 𝒟₁)
    (h𝒟₂ : memStep2Dist defaultQ defaultN defaultK T defaultEta (by decide)
      defaultMembershipThreshold t j κ μ ∈ 𝒟₂) :
    1 - rhoFnDefault - rhoFpDefault -
        mlweAdv defaultQ defaultN defaultK defaultK defaultEta 𝒟₁ -
        mlweAdv defaultQ defaultN (defaultK + 1) defaultK defaultEta 𝒟₂ ≤
      pmfAcceptProb (membershipExpPMF defaultQ defaultN defaultK T defaultEta (by decide)
        defaultMembershipThreshold t t κ μ) -
      pmfAcceptProb (membershipExpPMF defaultQ defaultN defaultK T defaultEta (by decide)
        defaultMembershipThreshold t j κ μ) := by
  have h := proposition_9_3_distinguishing_gap defaultK T htj κ μ
  rw [rhoFnBound_default] at h
  have hε₁ := mlweDistAdv_le_mlweAdv defaultQ defaultN defaultK defaultK defaultEta h𝒟₁
  have hε₂ := mlweDistAdv_le_mlweAdv defaultQ defaultN (defaultK + 1) defaultK defaultEta h𝒟₂
  linarith

end Proposition93

end Papers.arxiv_2609_38668

end
