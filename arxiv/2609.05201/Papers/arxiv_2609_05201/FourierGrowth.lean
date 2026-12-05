module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Escudero Gutiérrez, Miquel
   Saucedo, Carlos Palazuelos, "Optimal inequalities for completely bounded polynomials and the
   limitations of quantum query algorithms", arXiv:2609.05201 (v1),
   https://arxiv.org/abs/2609.05201. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05201.PolynomialMethod

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sharp High-Degree Fourier Growth Bounds for Quantum Query Algorithms

Optimal and near-optimal $\ell_1$ Fourier growth bounds at top and second-highest homogeneous
levels for completely bounded multilinear forms, standard sequential quantum query algorithms, and
quantum query algorithms with bounded adaptivity, formalizing Section 4 (and Theorem 1.6 with its
corollaries and remarks in Section 1.2) of `arXiv:2609.05201v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_05201.fourierCoeff_eq_sum_oddQuerySet_of_oracleVec`,
  `Papers.arxiv_2609_05201.fourierCoeff_eq_sum_oddQuerySet_of_tensorDiagPow`: exact Walsh–Fourier
  coefficient formulas summing multilinear tensor coefficients over fixed odd-multiplicity active
  query supports.
- `Papers.arxiv_2609_05201.fourierLevelL1_le_sqrt_choose_mul_multilinearCBNorm`,
  `Papers.arxiv_2609_05201.fourierLevelL1_sub_one_le_sqrt_choose_mul_multilinearCBNorm`: sharp
  completely bounded $k$-linear and $2t$-linear functional bounds on top and second-highest
  homogeneous Fourier $\ell_1$ norms.
- `Papers.arxiv_2609_05201.StandardQQA.fourierLevelL1_two_mul_le_sqrt_choose`,
  `Papers.arxiv_2609_05201.StandardQQA.fourierLevelL1_two_mul_le_exp_div`,
  `Papers.arxiv_2609_05201.StandardQQA.fourierLevelL1_two_mul_sub_one_le_sqrt_choose`: tight
  degree-$2t$ and degree-$(2t - 1)$ Fourier growth bounds for standard $t$-query quantum
  algorithms.
- `Papers.arxiv_2609_05201.fourierLevelL1_le_sqrt_choose_mul_choose_mul_multilinearCBNorm`,
  `Papers.arxiv_2609_05201.BoundedAdaptivityQQA.fourierLevelL1_two_mul_le_sqrt_choose_mul_choose`
  and `Papers.arxiv_2609_05201.BoundedAdaptivityQQA.fourierLevelL1_two_mul_le`: completely
  bounded $N$-linear binomial-product bound and bounded-adaptivity degree-$2t$ Fourier growth
  bounds.

## Source correspondence

In `paper.tex` (`arXiv:2609.05201v1`):
- Lemma 4.1:
  `Papers.arxiv_2609_05201.fourierCoeff_eq_sum_oddQuerySet_of_oracleVec`.
- Theorem 1.6 (and its key operator-evaluation identities in Section 1.2.2 and Section 4.1):
  `Papers.arxiv_2609_05201.fourierLevelL1_le_sqrt_choose_mul_multilinearCBNorm`,
  `Papers.arxiv_2609_05201.StandardQQA.fourierLevelL1_two_mul_le_sqrt_choose`,
  `Papers.arxiv_2609_05201.StandardQQA.fourierLevelL1_two_mul_le_exp_div`.
- Remark 4.2:
  `Papers.arxiv_2609_05201.fourierLevelL1_sub_one_le_sqrt_choose_mul_multilinearCBNorm`,
  `Papers.arxiv_2609_05201.StandardQQA.fourierLevelL1_two_mul_sub_one_le_sqrt_choose`.
- Lemma 4.4:
  `Papers.arxiv_2609_05201.fourierCoeff_eq_sum_oddQuerySet_of_tensorDiagPow`.
- Theorem 4.3 (and Equation (10) in Section 1.2.2):
  `Papers.arxiv_2609_05201.fourierLevelL1_le_sqrt_choose_mul_choose_mul_multilinearCBNorm`,
  `Papers.arxiv_2609_05201.BoundedAdaptivityQQA.fourierLevelL1_two_mul_le_sqrt_choose_mul_choose`
  and `Papers.arxiv_2609_05201.BoundedAdaptivityQQA.fourierLevelL1_two_mul_le`.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_05201

open scoped BigOperators

/-! ### Section 1: Fourier Coefficient Identities and Basis-Expansion Contractions -/

/-- If $p(x) = T((x, 1^n), \dots, (x, 1^n))$ for a $k$-linear form $T$ on $\mathbb{R}^{2n}$, then
every Walsh–Fourier coefficient $\widehat{p}(S)$ equals the sum of $T_{\mathbf{i}}$ over all
multi-indices $\mathbf{i} \in [2n]^k$ with odd-multiplicity active query set $S_{\mathbf{i}} = S$.
-/
theorem fourierCoeff_eq_sum_oddQuerySet_of_oracleVec {n k : ℕ}
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ Fin (2 * n) → ℝ) ℝ)
    {p : (Fin n → Bool) → ℝ} (hp : ∀ x, p x = T (fun _ ↦ oracleVec x))
    (S : Finset (Fin n)) :
    BooleanFunction.fourierCoeff p S =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin (2 * n) ↦ oddQuerySet idx = S),
        multilinearCoeff T idx := by
  have hp_eq : p = fun x ↦ ∑ idx : Fin k → Fin (2 * n),
      multilinearCoeff T idx * BooleanFunction.walshChar (oddQuerySet idx) x := by
    funext x; rw [hp x, multilinear_apply_eq_sum]
    exact Finset.sum_congr rfl fun idx _ ↦ by rw [prod_oracleVec_eq_walshChar]
  rw [hp_eq, BooleanFunction.fourierCoeff_sum]
  simp_rw [BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_walshChar,
    mul_ite, mul_one, mul_zero, ← Finset.sum_filter]

/-- If $p(x) = T((x, 1^n)^{\otimes t_0}, \dots, (x, 1^n)^{\otimes t_{N-1}})$ for an $N$-linear
form $T$, then $\widehat{p}(S)$ equals the sum of $T_{\mathbf{I}}$ over all tuples $\mathbf{I}$
whose flattened odd-multiplicity active query set equals $S$. -/
theorem fourierCoeff_eq_sum_oddQuerySet_of_tensorDiagPow {n N : ℕ} {tRound : Fin N → ℕ}
    (T : MultilinearMap (RingHom.id ℝ) (fun j : Fin N ↦ (Fin (tRound j) → Fin (2 * n)) → ℝ) ℝ)
    {p : (Fin n → Bool) → ℝ}
    (hp : ∀ x, p x = T (fun j ↦ tensorDiagPow (oracleVec x) (tRound j)))
    (S : Finset (Fin n)) :
    BooleanFunction.fourierCoeff p S =
      ∑ I ∈ Finset.univ.filter (fun I : (∀ j : Fin N, Fin (tRound j) → Fin (2 * n)) ↦
          oddQuerySet (fun q : Σ j : Fin N, Fin (tRound j) ↦ I q.1 q.2) = S),
        multilinearCoeff T I := by
  have hp_eq : p = fun x ↦ ∑ I : (∀ j : Fin N, Fin (tRound j) → Fin (2 * n)),
      multilinearCoeff T I *
        BooleanFunction.walshChar
          (oddQuerySet (fun q : Σ j : Fin N, Fin (tRound j) ↦ I q.1 q.2)) x := by
    funext x; rw [hp x, multilinear_apply_eq_sum]
    refine Finset.sum_congr rfl fun I _ ↦ congrArg (multilinearCoeff T I * ·) ?_
    calc (∏ j : Fin N, tensorDiagPow (oracleVec x) (tRound j) (I j))
        = ∏ j : Fin N, ∏ r : Fin (tRound j), oracleVec x (I j r) :=
          Finset.prod_congr rfl fun _ _ ↦ tensorDiagPow_apply _ _ _
      _ = ∏ q : Σ j : Fin N, Fin (tRound j), oracleVec x (I q.1 q.2) :=
          (Fintype.prod_sigma (f := fun q : Σ j : Fin N, Fin (tRound j) ↦
            oracleVec x (I q.1 q.2))).symm
      _ = BooleanFunction.walshChar
            (oddQuerySet (fun q : Σ j : Fin N, Fin (tRound j) ↦ I q.1 q.2)) x :=
          prod_oracleVec_eq_walshChar x _
  rw [hp_eq, BooleanFunction.fourierCoeff_sum]
  simp_rw [BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_walshChar,
    mul_ite, mul_one, mul_zero, ← Finset.sum_filter]

private def fourierSign {n : ℕ} (p : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  if 0 ≤ BooleanFunction.fourierCoeff p S then 1 else -1

private lemma fourierSign_sq {n : ℕ} (p : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierSign p S ^ 2 = 1 := by unfold fourierSign; split_ifs <;> ring

private lemma fourierSign_mul_fourierCoeff {n : ℕ} (p : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierSign p S * BooleanFunction.fourierCoeff p S = |BooleanFunction.fourierCoeff p S| := by
  unfold fourierSign; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (not_le.mp h)]

private abbrev eBasis {α : Type*} [DecidableEq α] (a : α) : EuclideanSpace ℝ α :=
  EuclideanSpace.single a (1 : ℝ)

private lemma norm_eBasis_le_one {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    ‖eBasis a‖ ≤ 1 := ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := α)).1 a).le

private lemma inner_eBasis_left {α : Type*} [Fintype α] [DecidableEq α] (a : α)
    (z : EuclideanSpace ℝ α) : inner ℝ (eBasis a) z = z a := by
  rw [EuclideanSpace.inner_single_left]; simp

private lemma inner_eBasis_eBasis {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    inner ℝ (eBasis a) (eBasis b) = if a = b then 1 else 0 := by
  rw [inner_eBasis_left, PiLp.single_apply, eq_comm]

private def basisCLM {α β : Type*} [Fintype α] [Fintype β]
    (f : α → EuclideanSpace ℝ β) : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ ∑ a : α, z a • f a
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }

private lemma basisCLM_apply {α β : Type*} [Fintype α] [Fintype β]
    (f : α → EuclideanSpace ℝ β) (z : EuclideanSpace ℝ α) :
    basisCLM f z = ∑ a : α, z a • f a := rfl

private lemma basisCLM_eBasis {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (f : α → EuclideanSpace ℝ β) (a₀ : α) : basisCLM f (eBasis a₀) = f a₀ := by
  rw [basisCLM_apply, Finset.sum_eq_single a₀]
  · simp [eBasis, PiLp.single_eq_same]
  · intro a _ hne; simp [eBasis, hne]
  · intro hm; exact absurd (Finset.mem_univ a₀) hm

private lemma norm_basisCLM_le_one {α β : Type*} [Fintype α] [Fintype β]
    {f : α → EuclideanSpace ℝ β} (hnorm : ∀ a, ‖f a‖ ≤ 1)
    (horth : ∀ a₁ a₂, a₁ ≠ a₂ → inner ℝ (f a₁) (f a₂) = 0) : ‖basisCLM f‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  have hsq : ‖basisCLM f z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, basisCLM_apply, sum_inner]
    have hdiag : ∀ a₁ ∈ (Finset.univ : Finset α),
        inner ℝ (z a₁ • f a₁) (∑ a₂ : α, z a₂ • f a₂) = z a₁ ^ 2 * ‖f a₁‖ ^ 2 := fun a₁ _ ↦ by
      rw [inner_sum, Finset.sum_eq_single a₁]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
      · intro a₂ _ hne
        rw [real_inner_smul_left, real_inner_smul_right, horth a₁ a₂ hne.symm]; ring
      · intro hm; exact absurd (Finset.mem_univ a₁) hm
    rw [Finset.sum_congr rfl hdiag, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have h1 : ‖f a‖ ^ 2 ≤ 1 := by nlinarith [hnorm a, norm_nonneg (f a)]
    nlinarith [sq_nonneg (z a), h1]
  nlinarith [norm_nonneg (basisCLM f z), norm_nonneg z, hsq]

private lemma card_filter_subtype_eq_choose {n a : ℕ} (T : Finset (Fin n)) :
    (Finset.univ.filter (fun u : {S : Finset (Fin n) // S.card ≤ a} ↦
      u.1.card = a ∧ Disjoint u.1 T)).card = (n - T.card).choose a := by
  have hbij : (Finset.univ.filter (fun u : {S : Finset (Fin n) // S.card ≤ a} ↦
      u.1.card = a ∧ Disjoint u.1 T)).card = ((Finset.univ \ T).powersetCard a).card := by
    refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun S hS ↦ ?_)
    · rcases (Finset.mem_filter.mp hu).2 with ⟨hc, hd⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hd⟩, hc⟩
    · rw [Finset.mem_powersetCard, Finset.subset_sdiff] at hS
      exact ⟨⟨S, hS.2.le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.2, hS.1.2⟩, rfl⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Fintype.card_fin]

private lemma fourierLevelL1_le_mul_multilinearCBNorm_of_inner {n k d : ℕ}
    {ι : Fin k → Type*} [∀ r, Fintype (ι r)]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (T : MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) ℝ)
    {X : ∀ r : Fin k, ι r → (H →L[ℝ] H)} (hX : ∀ r j, ‖X r j‖ ≤ 1)
    (u v : H) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (supp : (∀ r : Fin k, ι r) → Finset (Fin n)) (p : (Fin n → Bool) → ℝ) {D : ℝ} (hD : 0 < D)
    (hcoeff : ∀ S : Finset (Fin n), BooleanFunction.fourierCoeff p S =
      ∑ i ∈ Finset.univ.filter (fun i ↦ supp i = S), multilinearCoeff T i)
    (hinner : ∀ i : (∀ r : Fin k, ι r), inner ℝ u (clmFinProd (fun r ↦ X r (i r)) v) =
      if (supp i).card = d then fourierSign p (supp i) / D else 0) :
    fourierLevelL1 d p ≤ D * multilinearCBNorm T := by
  classical
  have heval : inner ℝ u (multilinearOpEval T X v) = fourierLevelL1 d p / D := by
    rw [multilinearOpEval_apply, inner_sum]
    simp_rw [inner_smul_right, hinner, mul_ite, mul_zero, ← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to
      (t := (Finset.univ : Finset (Finset (Fin n))).filter (fun S ↦ S.card = d)) (g := supp)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩),
      fourierLevelL1_eq_sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hScard : S.card = d := (Finset.mem_filter.mp hS).2
    have hfib : (Finset.univ.filter (fun i ↦ (supp i).card = d)).filter (fun i ↦ supp i = S) =
        Finset.univ.filter (fun i ↦ supp i = S) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hScard, h⟩⟩
    rw [hfib, ← Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2] :
        ∀ i ∈ Finset.univ.filter (fun i ↦ supp i = S),
          multilinearCoeff T i * (fourierSign p S / D) =
            multilinearCoeff T i * (fourierSign p (supp i) / D)),
      ← Finset.sum_mul, ← hcoeff S, mul_div_assoc', mul_comm, fourierSign_mul_fourierCoeff]
  have hbound : fourierLevelL1 d p / D ≤ multilinearCBNorm T := by
    rw [← heval]
    exact (le_abs_self _).trans (abs_inner_multilinearOpEval_le_multilinearCBNorm T hX hu hv)
  linarith [(div_le_iff₀ hD).mp hbound]

/-! ### Section 2: Standard Sequential Quantum Query Algorithms (Theorem 1.6 & Remark 4.2) -/

private abbrev StdIdx (n s : ℕ) := Unit ⊕ {S : Finset (Fin n) // S.card ≤ s - 1}

private def stdInitWave {n : ℕ} (p : (Fin n → Bool) → ℝ) (s : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (StdIdx n s) :=
  let D : ℝ := Real.sqrt (((n - 1).choose (s - 1) : ℕ) : ℝ)
  ∑ u ∈ Finset.univ.filter (fun u : {S : Finset (Fin n) // S.card ≤ s - 1} ↦
      u.1.card = s - 1 ∧ Disjoint u.1 {i}),
    (fourierSign p (insert i u.1) / D) • eBasis (Sum.inr u)

private def stdActiveOp {n : ℕ} (p : (Fin n → Bool) → ℝ) (s : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (StdIdx n s) →L[ℝ] EuclideanSpace ℝ (StdIdx n s) :=
  basisCLM fun q ↦ match q with
    | Sum.inl () => stdInitWave p s i
    | Sum.inr w =>
      if i ∈ w.1 then eBasis (Sum.inr ⟨w.1.erase i, Finset.card_erase_le.trans w.2⟩) else 0

private def stdLevelOp {n : ℕ} (p : (Fin n → Bool) → ℝ) (s : ℕ) (m : Fin (2 * n)) :
    EuclideanSpace ℝ (StdIdx n s) →L[ℝ] EuclideanSpace ℝ (StdIdx n s) :=
  if hm : m.val < n then stdActiveOp p s ⟨m.val, hm⟩ else ContinuousLinearMap.id ℝ _

private lemma norm_stdLevelOp_le_one {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    (p : (Fin n → Bool) → ℝ) (m : Fin (2 * n)) : ‖stdLevelOp p s m‖ ≤ 1 := by
  unfold stdLevelOp; split_ifs with hm
  · set i : Fin n := ⟨m.val, hm⟩
    set D : ℝ := Real.sqrt (((n - 1).choose (s - 1) : ℕ) : ℝ)
    have hpos : (0 : ℝ) < (((n - 1).choose (s - 1) : ℕ) : ℝ) :=
      by exact_mod_cast Nat.choose_pos (by omega)
    have hD_sq : D ^ 2 = (((n - 1).choose (s - 1) : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hwave_norm : ‖stdInitWave p s i‖ ≤ 1 := by
      set Top := Finset.univ.filter (fun u : {S : Finset (Fin n) // S.card ≤ s - 1} ↦
        u.1.card = s - 1 ∧ Disjoint u.1 {i})
      have hsq : ‖stdInitWave p s i‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, stdInitWave, sum_inner]
        have hdiag : ∀ u₁ ∈ Top,
            inner ℝ ((fourierSign p (insert i u₁.1) / D) • eBasis (Sum.inr u₁ : StdIdx n s))
              (∑ u₂ ∈ Top, (fourierSign p (insert i u₂.1) / D) •
                eBasis (Sum.inr u₂ : StdIdx n s)) = 1 / D ^ 2 := fun u₁ hu₁ ↦ by
          rw [inner_sum, Finset.sum_eq_single u₁]
          · rw [real_inner_smul_left, real_inner_smul_right, inner_eBasis_eBasis]
            simp [div_pow, fourierSign_sq, ← sq]
          · intro u₂ _ hne
            rw [real_inner_smul_left, real_inner_smul_right, inner_eBasis_eBasis]; simp [hne.symm]
          · intro hnot; exact absurd hu₁ hnot
        have hcard := card_filter_subtype_eq_choose (a := s - 1) ({i} : Finset (Fin n))
        rw [Finset.card_singleton] at hcard
        rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul, hcard, hD_sq,
          mul_one_div, div_self hpos.ne']
      nlinarith [norm_nonneg (stdInitWave p s i), hsq]
    have hwave_orth : ∀ w : {S : Finset (Fin n) // S.card ≤ s - 1},
        inner ℝ (stdInitWave p s i)
          (if i ∈ w.1 then eBasis (Sum.inr ⟨w.1.erase i, Finset.card_erase_le.trans w.2⟩)
            else 0) = 0 := fun w ↦ by
      split_ifs with hiw
      · rw [stdInitWave, sum_inner]; refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hlt : (w.1.erase i).card < s - 1 := (Finset.card_erase_lt_of_mem hiw).trans_le w.2
        have hne : u ≠ ⟨w.1.erase i, Finset.card_erase_le.trans w.2⟩ := fun heq ↦ by
          have hv : u.1 = w.1.erase i := congrArg Subtype.val heq
          exact hlt.ne (hv ▸ (Finset.mem_filter.mp hu).2.1)
        rw [real_inner_smul_left, inner_eBasis_eBasis]; simp [hne]
      · simp
    refine norm_basisCLM_le_one (fun q ↦ ?_) (fun q₁ q₂ hne ↦ ?_)
    · rcases q with ⟨⟩ | w
      · exact hwave_norm
      · dsimp only; split_ifs <;> [exact norm_eBasis_le_one _; simp]
    · rcases q₁ with ⟨⟩ | w₁ <;> rcases q₂ with ⟨⟩ | w₂
      · exact absurd rfl hne
      · exact hwave_orth w₂
      · rw [real_inner_comm]; exact hwave_orth w₁
      · dsimp only; split_ifs with h₁ h₂ <;> try simp
        have hw_ne : w₁ ≠ w₂ := fun h ↦ hne (congrArg Sum.inr h)
        have her_ne : (⟨w₁.1.erase i, Finset.card_erase_le.trans w₁.2⟩ :
            {S : Finset (Fin n) // S.card ≤ s - 1}) ≠
            ⟨w₂.1.erase i, Finset.card_erase_le.trans w₂.2⟩ := fun heq ↦ hw_ne <| Subtype.ext <| by
          have her : w₁.1.erase i = w₂.1.erase i := congrArg Subtype.val heq
          rw [← Finset.insert_erase h₁, ← Finset.insert_erase h₂, her]
        rw [inner_eBasis_eBasis]; simp [her_ne]
  · exact ContinuousLinearMap.norm_id_le

private def activeFiber {n k : ℕ} (idx : Fin k → Fin (2 * n)) (j : Fin n) : Finset (Fin k) :=
  Finset.univ.filter fun r : Fin k ↦ (idx r).val = j.val

private def activeCount {n k : ℕ} (idx : Fin k → Fin (2 * n)) : ℕ :=
  (Finset.univ.filter fun r : Fin k ↦ (idx r).val < n).card

private def activeSet {n k : ℕ} (idx : Fin k → Fin (2 * n)) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ (activeFiber idx j).Nonempty

private def activeInj {n k : ℕ} (idx : Fin k → Fin (2 * n)) : Prop :=
  ∀ j : Fin n, (activeFiber idx j).card ≤ 1

private local instance instDecidableActiveInj {n k : ℕ} (idx : Fin k → Fin (2 * n)) :
    Decidable (activeInj idx) :=
  inferInstanceAs (Decidable (∀ j : Fin n, (activeFiber idx j).card ≤ 1))

private lemma activeCount_eq_sum_fiber {n k : ℕ} (idx : Fin k → Fin (2 * n)) :
    activeCount idx = ∑ j : Fin n, (activeFiber idx j).card := by
  have hpart : Finset.univ.filter (fun r : Fin k ↦ (idx r).val < n) =
      Finset.univ.biUnion (activeFiber idx) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, activeFiber]
    exact ⟨fun h ↦ ⟨⟨(idx r).val, h⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [activeCount, hpart, Finset.card_biUnion]
  intro j₁ _ j₂ _ hne; exact Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ by
    simp only [activeFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    exact hne (Fin.ext (hr₁.symm.trans hr₂))

private lemma card_oddQuerySet_le_activeCount {n k : ℕ} (idx : Fin k → Fin (2 * n)) :
    (oddQuerySet idx).card ≤ activeCount idx := by
  rw [oddQuerySet_def, Finset.card_filter, activeCount_eq_sum_fiber]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  change (if Odd (activeFiber idx j).card then 1 else 0) ≤ (activeFiber idx j).card
  split_ifs with h <;> [exact h.pos; exact Nat.zero_le _]

private lemma card_oddQuerySet_mod_two_eq_activeCount_mod_two {n k : ℕ}
    (idx : Fin k → Fin (2 * n)) : (oddQuerySet idx).card % 2 = activeCount idx % 2 := by
  rw [oddQuerySet_def, Finset.card_filter, activeCount_eq_sum_fiber, Finset.sum_nat_mod,
    Finset.sum_nat_mod (s := Finset.univ) (f := fun j : Fin n ↦ (activeFiber idx j).card)]
  refine congrArg (· % 2) (Finset.sum_congr rfl fun j _ ↦ ?_)
  change (if Odd (activeFiber idx j).card then 1 else 0) % 2 = (activeFiber idx j).card % 2
  rcases Nat.even_or_odd (activeFiber idx j).card with hm | hm
  · simp [Nat.not_odd_iff_even.mpr hm, Nat.even_iff.mp hm]
  · simp [hm, Nat.odd_iff.mp hm]

private lemma oddQuerySet_eq_activeSet_of_activeInj {n k : ℕ} {idx : Fin k → Fin (2 * n)}
    (hinj : activeInj idx) :
    oddQuerySet idx = activeSet idx ∧ (activeSet idx).card = activeCount idx := by
  have hfib : ∀ j : Fin n,
      (if (activeFiber idx j).Nonempty then 1 else 0) = (activeFiber idx j).card ∧
      (Odd (activeFiber idx j).card ↔ (activeFiber idx j).Nonempty) := fun j ↦ by
    have hle := hinj j
    rcases Nat.eq_zero_or_pos (activeFiber idx j).card with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0]; simp
    · have h1 : (activeFiber idx j).card = 1 := by omega
      simp [h1, Finset.card_pos.mp hpos]
  refine ⟨Finset.ext fun j ↦ ?_, ?_⟩
  · rw [mem_oddQuerySet_iff, activeSet, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨Finset.mem_univ _, (hfib j).2.mp h⟩, fun h ↦ (hfib j).2.mpr h.2⟩
  · rw [activeSet, Finset.card_filter, activeCount_eq_sum_fiber]
    exact Finset.sum_congr rfl fun j _ ↦ (hfib j).1

private lemma activeInj_of_card_oddQuerySet_eq_activeCount {n k : ℕ}
    {idx : Fin k → Fin (2 * n)} (heq : (oddQuerySet idx).card = activeCount idx) :
    activeInj idx := by
  rw [oddQuerySet_def, Finset.card_filter, activeCount_eq_sum_fiber] at heq
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (if Odd (activeFiber idx j).card then 1 else 0) ≤ (activeFiber idx j).card := fun j _ ↦ by
    split_ifs with h <;> [exact h.pos; exact Nat.zero_le _]
  intro j; have hj := (Finset.sum_eq_sum_iff_of_le hle).mp heq j (Finset.mem_univ j)
  split_ifs at hj <;> omega

private lemma card_filter_snoc {α : Type*} {k : ℕ} (P : α → Prop) [DecidablePred P]
    (idx : Fin k → α) (m : α) :
    (Finset.univ.filter (fun r : Fin (k + 1) ↦ P (Fin.snoc (α := fun _ ↦ α) idx m r))).card =
      (Finset.univ.filter (fun r : Fin k ↦ P (idx r))).card + if P m then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  congr 1
  · exact Finset.sum_congr rfl fun r _ ↦ by simp only [Fin.snoc_castSucc]
  · simp only [Fin.snoc_last]

private lemma active_snoc_props {n k : ℕ} (idx : Fin k → Fin (2 * n)) (m : Fin (2 * n)) :
    let idxS := Fin.snoc idx m
    ((¬ m.val < n) →
      activeCount idxS = activeCount idx ∧ activeSet idxS = activeSet idx ∧
      (activeInj idxS ↔ activeInj idx)) ∧
    (∀ hm : m.val < n,
      let im : Fin n := ⟨m.val, hm⟩
      activeCount idxS = activeCount idx + 1 ∧
      activeSet idxS = insert im (activeSet idx) ∧
      (activeInj idxS ↔ activeInj idx ∧ im ∉ activeSet idx)) := by
  intro idxS
  have hfib : ∀ j : Fin n, (activeFiber idxS j).card =
      (activeFiber idx j).card + if m.val = j.val then 1 else 0 := fun j ↦
    card_filter_snoc (fun x : Fin (2 * n) ↦ x.val = j.val) idx m
  have hcnt : activeCount idxS = activeCount idx + if m.val < n then 1 else 0 :=
    card_filter_snoc (fun x : Fin (2 * n) ↦ x.val < n) idx m
  refine ⟨fun hge ↦ ?_, fun hm ↦ ?_⟩
  · have h0 : ∀ j : Fin n, ¬ (m.val = j.val) := fun j ↦ by have := j.isLt; omega
    have hc : ∀ j : Fin n, (activeFiber idxS j).card = (activeFiber idx j).card := fun j ↦ by
      simp [hfib j, h0 j]
    exact ⟨by simp [hcnt, hge], by ext j; simp [activeSet, ← Finset.card_pos, hc j],
      by simp [activeInj, hc]⟩
  · set im : Fin n := ⟨m.val, hm⟩
    have him : ∀ j : Fin n, (m.val = j.val) ↔ j = im := fun j ↦
      ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩
    refine ⟨by simp [hcnt, hm], ?_, ?_⟩
    · ext j; simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        ← Finset.card_pos, hfib j, him j]
      by_cases hj : j = im <;> simp [hj]
    · simp only [activeInj, activeSet, Finset.mem_filter, Finset.mem_univ, true_and,
        ← Finset.card_pos, hfib, him]
      refine ⟨fun h ↦ ⟨fun j ↦ by have hj := h j; split_ifs at hj <;> omega,
        by have hi := h im; simp only [↓reduceIte] at hi; omega⟩, fun ⟨h, h0⟩ j ↦ ?_⟩
      by_cases hj : j = im
      · subst hj; simp only [↓reduceIte]; omega
      · simp [hj, h j]

private lemma clmFinProd_comp_snoc {H α : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : ℕ} (g : α → (H →L[ℝ] H)) (idx : Fin (k + 1) → α) (x : H) :
    clmFinProd (fun r ↦ g (idx r)) x =
      clmFinProd (fun r ↦ g (Fin.init idx r)) (g (idx (Fin.last k)) x) := by
  have h : (fun r ↦ g (idx r)) = Fin.snoc (fun r ↦ g (Fin.init idx r)) (g (idx (Fin.last k))) :=
    funext fun r ↦ Fin.lastCases (by simp) (fun _ ↦ by simp [Fin.init]) r
  rw [h, clmFinProd_snoc, ContinuousLinearMap.comp_apply]

private lemma clmFinProd_stdLevelOp_eBasis_inr {n s : ℕ} (p : (Fin n → Bool) → ℝ) :
    ∀ {k : ℕ} (idx : Fin k → Fin (2 * n)) (w : {S : Finset (Fin n) // S.card ≤ s - 1}),
      clmFinProd (fun r : Fin k ↦ stdLevelOp p s (idx r)) (eBasis (Sum.inr w)) =
        if activeInj idx ∧ activeSet idx ⊆ w.1 then
          eBasis (Sum.inr ⟨w.1 \ activeSet idx,
            (Finset.card_le_card Finset.sdiff_subset).trans w.2⟩)
        else 0
  | 0, idx, w => by
    have hinj : activeInj idx := fun j ↦ by simp [activeFiber]
    have hset : activeSet idx = ∅ := by ext j; simp [activeSet, activeFiber]
    simp [hinj, hset]
  | k + 1, idx, w => by
    have hsnoc : idx = Fin.snoc (Fin.init idx) (idx (Fin.last k)) := (Fin.snoc_init_self idx).symm
    rw [clmFinProd_comp_snoc (stdLevelOp p s) idx]
    set idx' := Fin.init idx; set m := idx (Fin.last k)
    by_cases hm : m.val < n
    · obtain ⟨_, hset_s, hinj_s⟩ := (active_snoc_props idx' m).2 hm
      set im : Fin n := ⟨m.val, hm⟩
      have hset : activeSet idx = insert im (activeSet idx') := hsnoc.symm ▸ hset_s
      have hinj_iff : activeInj idx ↔ activeInj idx' ∧ im ∉ activeSet idx' := hsnoc.symm ▸ hinj_s
      have hop : stdLevelOp p s m = stdActiveOp p s im := by simp [stdLevelOp, hm, im]
      rw [hop, stdActiveOp, basisCLM_eBasis]; dsimp only
      by_cases hiw : im ∈ w.1
      · simp only [hiw, ↓reduceIte, clmFinProd_stdLevelOp_eBasis_inr p idx']
        have hcond : (activeInj idx' ∧ activeSet idx' ⊆ w.1.erase im) ↔
            (activeInj idx ∧ activeSet idx ⊆ w.1) := by
          rw [hinj_iff, hset, Finset.insert_subset_iff, Finset.subset_erase]
          exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, hiw, h2⟩, fun ⟨⟨h1, h3⟩, _, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
        have hsdiff : w.1.erase im \ activeSet idx' = w.1 \ activeSet idx := by
          rw [hset]; ext x; simp [and_assoc, and_left_comm]
        by_cases h2 : activeInj idx ∧ activeSet idx ⊆ w.1
        · simp only [hcond.mpr h2, h2, and_self, ↓reduceIte]
          exact congrArg (eBasis ∘ Sum.inr) (Subtype.ext hsdiff)
        · simp [mt hcond.mp h2, h2]
      · have hnfull : ¬ (activeInj idx ∧ activeSet idx ⊆ w.1) := by
          rw [hset, Finset.insert_subset_iff]; exact fun h ↦ hiw h.2.1
        simp [hiw, hnfull]
    · obtain ⟨_, hset_s, hinj_s⟩ := (active_snoc_props idx' m).1 hm
      have hset : activeSet idx = activeSet idx' := hsnoc.symm ▸ hset_s
      have hinj_iff : activeInj idx ↔ activeInj idx' := hsnoc.symm ▸ hinj_s
      have hop : stdLevelOp p s m = ContinuousLinearMap.id ℝ _ := by simp [stdLevelOp, hm]
      rw [hop, ContinuousLinearMap.id_apply, clmFinProd_stdLevelOp_eBasis_inr p idx']
      by_cases h2 : activeInj idx ∧ activeSet idx ⊆ w.1
      · have h1 : activeInj idx' ∧ activeSet idx' ⊆ w.1 := ⟨hinj_iff.mp h2.1, hset ▸ h2.2⟩
        simp [h1, h2, hset]
      · have h1 : ¬ (activeInj idx' ∧ activeSet idx' ⊆ w.1) :=
          fun h ↦ h2 ⟨hinj_iff.mpr h.1, hset.symm ▸ h.2⟩
        simp [h1, h2]

private lemma inner_stdEmpty_clmFinProd_stdLevelOp {n s : ℕ} (hs : 1 ≤ s)
    (p : (Fin n → Bool) → ℝ) :
    ∀ {k : ℕ} (idx : Fin k → Fin (2 * n)),
      inner ℝ (eBasis (Sum.inr ⟨∅, by simp⟩ : StdIdx n s))
          (clmFinProd (fun r : Fin k ↦ stdLevelOp p s (idx r))
            (eBasis (Sum.inl () : StdIdx n s))) =
        if activeInj idx ∧ activeCount idx = s then
          fourierSign p (oddQuerySet idx) / Real.sqrt (((n - 1).choose (s - 1) : ℕ) : ℝ)
        else 0
  | 0, idx => by
    have hcnt : activeCount idx = 0 := by simp [activeCount]
    rw [clmFinProd_zero, ContinuousLinearMap.id_apply, inner_eBasis_eBasis]
    simp [show activeCount idx ≠ s by omega]
  | k + 1, idx => by
    classical
    have hsnoc : idx = Fin.snoc (Fin.init idx) (idx (Fin.last k)) := (Fin.snoc_init_self idx).symm
    rw [clmFinProd_comp_snoc (stdLevelOp p s) idx]
    set idx' := Fin.init idx; set m := idx (Fin.last k)
    by_cases hm : m.val < n
    · obtain ⟨hcnt_s, hset_s, hinj_s⟩ := (active_snoc_props idx' m).2 hm
      set im : Fin n := ⟨m.val, hm⟩
      have hcnt : activeCount idx = activeCount idx' + 1 := hsnoc.symm ▸ hcnt_s
      have hset : activeSet idx = insert im (activeSet idx') := hsnoc.symm ▸ hset_s
      have hinj_iff : activeInj idx ↔ activeInj idx' ∧ im ∉ activeSet idx' := hsnoc.symm ▸ hinj_s
      have hop : stdLevelOp p s m = stdActiveOp p s im := by simp [stdLevelOp, hm, im]
      rw [hop, stdActiveOp, basisCLM_eBasis, stdInitWave, map_sum, inner_sum]
      set D : ℝ := Real.sqrt (((n - 1).choose (s - 1) : ℕ) : ℝ)
      by_cases hgood : activeInj idx ∧ activeCount idx = s
      · rcases hgood with ⟨hinj, hc_eq⟩
        rcases hinj_iff.mp hinj with ⟨hinj', him_not⟩
        rcases oddQuerySet_eq_activeSet_of_activeInj hinj' with ⟨_, hcard'⟩
        rcases oddQuerySet_eq_activeSet_of_activeInj hinj with ⟨hodd_full, _⟩
        set u₀ : {S : Finset (Fin n) // S.card ≤ s - 1} := ⟨activeSet idx', by omega⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hinj, hc_eq⟩ h, Finset.sum_eq_single u₀]
        · rw [map_smul, real_inner_smul_right, clmFinProd_stdLevelOp_eBasis_inr p idx' u₀,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hinj', Finset.Subset.rfl⟩ h]
          have hins_eq : insert im (activeSet idx') = oddQuerySet idx := by rw [hodd_full, hset]
          simp [u₀, hins_eq, D]
        · intro u _ hne
          rw [map_smul, real_inner_smul_right, clmFinProd_stdLevelOp_eBasis_inr p idx' u]
          split_ifs with hsub <;> [skip; simp]
          rw [inner_eBasis_eBasis]
          have hne_e : (Sum.inr ⟨u.1 \ activeSet idx',
              (Finset.card_le_card Finset.sdiff_subset).trans u.2⟩ : StdIdx n s) ≠
              Sum.inr ⟨∅, by simp⟩ := fun heq ↦
            hne (Subtype.ext (Finset.Subset.antisymm
              (Finset.sdiff_eq_empty_iff_subset.mp (congrArg Subtype.val (Sum.inr.inj heq)))
              hsub.2))
          simp [hne_e.symm]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [u₀]; omega,
            Finset.disjoint_singleton_right.mpr him_not⟩) hnot
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgood]
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        rw [map_smul, real_inner_smul_right, clmFinProd_stdLevelOp_eBasis_inr p idx' u]
        split_ifs with hsub <;> [skip; simp]
        rw [inner_eBasis_eBasis]
        have hne_e : (Sum.inr ⟨u.1 \ activeSet idx',
            (Finset.card_le_card Finset.sdiff_subset).trans u.2⟩ : StdIdx n s) ≠
            Sum.inr ⟨∅, by simp⟩ := fun heq ↦ by
          have hu_eq : u.1 = activeSet idx' := Finset.Subset.antisymm
            (Finset.sdiff_eq_empty_iff_subset.mp (congrArg Subtype.val (Sum.inr.inj heq))) hsub.2
          rcases (Finset.mem_filter.mp hu).2 with ⟨hucard, hudisj⟩
          have him_not : im ∉ activeSet idx' := hu_eq ▸ Finset.disjoint_singleton_right.mp hudisj
          have hcard' := (oddQuerySet_eq_activeSet_of_activeInj hsub.1).2
          exact hgood ⟨hinj_iff.mpr ⟨hsub.1, him_not⟩,
            by rw [hcnt, ← hcard', ← hu_eq, hucard]; omega⟩
        simp [hne_e.symm]
    · obtain ⟨hcnt_s, hset_s, hinj_s⟩ := (active_snoc_props idx' m).1 hm
      have hcnt : activeCount idx = activeCount idx' := hsnoc.symm ▸ hcnt_s
      have hset : activeSet idx = activeSet idx' := hsnoc.symm ▸ hset_s
      have hinj_iff : activeInj idx ↔ activeInj idx' := hsnoc.symm ▸ hinj_s
      have hop : stdLevelOp p s m = ContinuousLinearMap.id ℝ _ := by simp [stdLevelOp, hm]
      rw [hop, ContinuousLinearMap.id_apply, inner_stdEmpty_clmFinProd_stdLevelOp hs p idx']
      by_cases hg : activeInj idx ∧ activeCount idx = s
      · have hg' : activeInj idx' ∧ activeCount idx' = s := ⟨hinj_iff.mp hg.1, hcnt ▸ hg.2⟩
        have hodd_eq : oddQuerySet idx' = oddQuerySet idx := by
          rw [(oddQuerySet_eq_activeSet_of_activeInj hg'.1).1,
            (oddQuerySet_eq_activeSet_of_activeInj hg.1).1, hset]
        simp [hg', hg, hodd_eq]
      · have hg' : ¬ (activeInj idx' ∧ activeCount idx' = s) :=
          fun h ↦ hg ⟨hinj_iff.mpr h.1, hcnt.trans h.2⟩
        simp [hg', hg]

private lemma fourierLevelL1_le_sqrt_choose_of_iff {n k s : ℕ} (hs : 1 ≤ s)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ Fin (2 * n) → ℝ) ℝ)
    {p : (Fin n → Bool) → ℝ} (hp : ∀ x, p x = T (fun _ ↦ oracleVec x))
    (hiff : ∀ idx : Fin k → Fin (2 * n),
      (activeInj idx ∧ activeCount idx = s) ↔ (oddQuerySet idx).card = s) :
    fourierLevelL1 s p ≤
      Real.sqrt (((n - 1).choose (s - 1) : ℕ) : ℝ) * multilinearCBNorm T := by
  classical
  rcases lt_or_ge n s with hlt | hle
  · rw [fourierLevelL1_eq_zero_of_gt_card (by simpa using hlt)]
    exact mul_nonneg (Real.sqrt_nonneg _) (multilinearCBNorm_nonneg T)
  · have hD : 0 < Real.sqrt (((n - 1).choose (s - 1) : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega))
    refine fourierLevelL1_le_mul_multilinearCBNorm_of_inner T
      (X := fun _ m ↦ stdLevelOp p s m) (fun _ m ↦ norm_stdLevelOp_le_one hs hle p m)
      (eBasis (Sum.inr ⟨∅, by simp⟩ : StdIdx n s)) (eBasis (Sum.inl () : StdIdx n s))
      (norm_eBasis_le_one _) (norm_eBasis_le_one _) oddQuerySet p hD
      (fourierCoeff_eq_sum_oddQuerySet_of_oracleVec T hp) fun idx ↦ ?_
    rw [inner_stdEmpty_clmFinProd_stdLevelOp hs p idx]
    by_cases h2 : (oddQuerySet idx).card = s
    · simp [(hiff idx).mpr h2, h2]
    · simp [mt (hiff idx).mp h2, h2]

/-- Completely bounded $k$-linear functional bound on the top homogeneous Fourier level: if
$p(x) = T((x, 1^n), \dots, (x, 1^n))$ for a $k$-linear form $T$ ($1 \le k$), then
$\|\widehat{p}_k\|_{\ell_1} \le \sqrt{\binom{n - 1}{k - 1}}\,\|T\|_{\mathrm{cb}}$. -/
theorem fourierLevelL1_le_sqrt_choose_mul_multilinearCBNorm {n k : ℕ} (hk : 1 ≤ k)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ Fin (2 * n) → ℝ) ℝ)
    {p : (Fin n → Bool) → ℝ} (hp : ∀ x, p x = T (fun _ ↦ oracleVec x)) :
    fourierLevelL1 k p ≤
      Real.sqrt (((n - 1).choose (k - 1) : ℕ) : ℝ) * multilinearCBNorm T := by
  refine fourierLevelL1_le_sqrt_choose_of_iff hk T hp fun idx ↦ ⟨fun ⟨hinj, hcnt⟩ ↦ ?_, fun hc ↦ ?_⟩
  · rcases oddQuerySet_eq_activeSet_of_activeInj hinj with ⟨hodd, hcard⟩
    rw [hodd, hcard, hcnt]
  · have hle1 := card_oddQuerySet_le_activeCount idx
    have hle2 : activeCount idx ≤ k := by
      simpa [activeCount] using
        (Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun r ↦ (idx r).val < n))
    exact ⟨activeInj_of_card_oddQuerySet_eq_activeCount (by omega), by omega⟩

/-- Completely bounded $2t$-linear functional bound on the second-highest homogeneous Fourier level:
if $p(x) = T((x, 1^n), \dots, (x, 1^n))$ for a $2t$-linear form $T$ ($1 \le t$), then
$\|\widehat{p}_{2t - 1}\|_{\ell_1} \le \sqrt{\binom{n - 1}{2t - 2}}\,\|T\|_{\mathrm{cb}}$. -/
theorem fourierLevelL1_sub_one_le_sqrt_choose_mul_multilinearCBNorm {n t : ℕ} (ht : 1 ≤ t)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (2 * t) ↦ Fin (2 * n) → ℝ) ℝ)
    {p : (Fin n → Bool) → ℝ} (hp : ∀ x, p x = T (fun _ ↦ oracleVec x)) :
    fourierLevelL1 (2 * t - 1) p ≤
      Real.sqrt (((n - 1).choose (2 * t - 2) : ℕ) : ℝ) * multilinearCBNorm T := by
  have hs_sub : (2 * t - 1) - 1 = 2 * t - 2 := by omega
  rw [← hs_sub]
  refine fourierLevelL1_le_sqrt_choose_of_iff (by omega) T hp fun idx ↦
    ⟨fun ⟨hinj, hcnt⟩ ↦ ?_, fun hc ↦ ?_⟩
  · rcases oddQuerySet_eq_activeSet_of_activeInj hinj with ⟨hodd, hcard⟩
    rw [hodd, hcard, hcnt]
  · have hle1 := card_oddQuerySet_le_activeCount idx
    have hle2 : activeCount idx ≤ 2 * t := by
      simpa [activeCount] using
        (Finset.card_filter_le (Finset.univ : Finset (Fin (2 * t))) (fun r ↦ (idx r).val < n))
    have hmod := card_oddQuerySet_mod_two_eq_activeCount_mod_two idx
    exact ⟨activeInj_of_card_oddQuerySet_eq_activeCount (by omega), by omega⟩

/-- Tight top-level Fourier growth bound for standard $t$-query quantum query algorithms:
$\|\widehat{p}_{2t}\|_{\ell_1} \le \sqrt{\binom{n - 1}{2t - 1}}$. -/
theorem StandardQQA.fourierLevelL1_two_mul_le_sqrt_choose {n t : ℕ} (A : StandardQQA n t) :
    fourierLevelL1 (2 * t) A.acceptProb ≤
      Real.sqrt (((n - 1).choose (2 * t - 1) : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp only [Nat.mul_zero, Nat.zero_sub, Nat.choose_zero_right, Nat.cast_one, Real.sqrt_one]
    rw [fourierLevelL1_def, Finset.powersetCard_zero, Finset.sum_singleton,
      BooleanFunction.fourierCoeff_empty,
      abs_of_nonneg (BooleanFunction.cubeExpect_nonneg A.acceptProb_nonneg)]
    rw [← BooleanFunction.cubeExpect_const (ι := Fin n) 1]
    exact BooleanFunction.cubeExpect_mono A.acceptProb_le_one
  · rcases A.exists_cb_multilinear with ⟨T, hT, hcb⟩
    exact (fourierLevelL1_le_sqrt_choose_mul_multilinearCBNorm (by omega) T hT).trans
      ((mul_le_mul_of_nonneg_left hcb (Real.sqrt_nonneg _)).trans_eq (mul_one _))

/-- Closed-form top-level Fourier growth bound
$\|\widehat{p}_{2t}\|_{\ell_1} \le (e n / (2t - 1))^{(2t - 1)/2}$ for standard $t$-query quantum
algorithms ($1 \le t$). -/
theorem StandardQQA.fourierLevelL1_two_mul_le_exp_div {n t : ℕ} (ht : 1 ≤ t)
    (A : StandardQQA n t) :
    fourierLevelL1 (2 * t) A.acceptProb ≤
      (Real.exp 1 * (n : ℝ) / ((2 * t - 1 : ℕ) : ℝ)) ^ (((2 * t - 1 : ℕ) : ℝ) / 2) := by
  set m := 2 * t - 1
  set B : ℝ := Real.exp 1 * (n : ℝ) / (m : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  have hchoose : (((n - 1).choose m : ℕ) : ℝ) ≤ B ^ m :=
    (Nat.cast_le.mpr (Nat.choose_le_choose m (Nat.sub_le n 1))).trans
      (Real.choose_le_exp_mul_div_pow n (by omega))
  calc fourierLevelL1 (2 * t) A.acceptProb
      ≤ Real.sqrt (((n - 1).choose m : ℕ) : ℝ) := A.fourierLevelL1_two_mul_le_sqrt_choose
    _ ≤ Real.sqrt (B ^ m) := Real.sqrt_le_sqrt hchoose
    _ = B ^ ((m : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast B m, ← Real.rpow_mul hB_nn]; congr 1; ring

/-- Second-highest-level Fourier growth bound
$\|\widehat{p}_{2t - 1}\|_{\ell_1} \le \sqrt{\binom{n - 1}{2t - 2}}$ for standard $t$-query
quantum algorithms ($1 \le t$). -/
theorem StandardQQA.fourierLevelL1_two_mul_sub_one_le_sqrt_choose {n t : ℕ} (ht : 1 ≤ t)
    (A : StandardQQA n t) :
    fourierLevelL1 (2 * t - 1) A.acceptProb ≤
      Real.sqrt (((n - 1).choose (2 * t - 2) : ℕ) : ℝ) := by
  rcases A.exists_cb_multilinear with ⟨T, hT, hcb⟩
  exact (fourierLevelL1_sub_one_le_sqrt_choose_mul_multilinearCBNorm ht T hT).trans
    ((mul_le_mul_of_nonneg_left hcb (Real.sqrt_nonneg _)).trans_eq (mul_one _))

/-! ### Section 3: Quantum Query Algorithms with Bounded Adaptivity (Theorem 4.3) -/

private abbrev AdaptIdx (n b a : ℕ) :=
  {S' : Finset (Fin n) // S'.card ≤ b} ⊕ {S : Finset (Fin n) // S.card ≤ a}

private lemma sum_split_at_index {N : ℕ} (uRound : Fin N → ℕ) (j₀ : Fin N) :
    uRound j₀ +
      (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j₀ < j), uRound j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < j₀), uRound j) =
      ∑ j : Fin N, uRound j := by
  rw [← Finset.add_sum_erase Finset.univ uRound (Finset.mem_univ j₀),
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j₀) (fun j ↦ j₀ < j), add_assoc]
  congr 1; congr 1
  · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      true_and, and_true, Fin.lt_def, ne_eq, Fin.ext_iff]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      true_and, and_true, Fin.lt_def, ne_eq, Fin.ext_iff]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

private lemma choose_mul_choose_symm (m a b : ℕ) :
    m.choose b * (m - b).choose a = m.choose a * (m - a).choose b := by
  have h1 := Nat.choose_mul (n := m) (k := a + b) (s := b) (Nat.le_add_left b a)
  have h2 := Nat.choose_mul (n := m) (k := a + b) (s := a) (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel] at h1; rw [Nat.add_sub_cancel_left] at h2
  rw [← h1, ← h2, Nat.choose_symm_add]

private lemma card_union_eq_add_iff {α : Type*} [DecidableEq α] {A B : Finset α} {a b : ℕ}
    (hA : A.card ≤ a) (hB : B.card ≤ b) :
    (A ∪ B).card = a + b ↔ A.card = a ∧ B.card = b ∧ Disjoint A B := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb, hd⟩ ↦ by rw [Finset.card_union_of_disjoint hd, ha, hb]⟩
  have hadd := Finset.card_union_add_card_inter A B
  have hi0 : (A ∩ B).card = 0 := by omega
  exact ⟨by omega, by omega, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hi0)⟩

private def adaptRightOp {n b a : ℕ} (u : ℕ) (SI : Finset (Fin n)) :
    EuclideanSpace ℝ (AdaptIdx n b a) →L[ℝ] EuclideanSpace ℝ (AdaptIdx n b a) :=
  basisCLM fun q ↦ match q with
    | Sum.inl _ => 0
    | Sum.inr w => if h : SI.card = u ∧ Disjoint SI w.1 ∧ (w.1 ∪ SI).card ≤ a then
        eBasis (Sum.inr ⟨w.1 ∪ SI, h.2.2⟩) else 0

private def adaptLeftOp {n b a : ℕ} (u : ℕ) (SI : Finset (Fin n)) :
    EuclideanSpace ℝ (AdaptIdx n b a) →L[ℝ] EuclideanSpace ℝ (AdaptIdx n b a) :=
  basisCLM fun q ↦ match q with
    | Sum.inr _ => 0
    | Sum.inl v => if SI.card = u ∧ SI ⊆ v.1 then
        eBasis (Sum.inl ⟨v.1 \ SI, (Finset.card_le_card Finset.sdiff_subset).trans v.2⟩) else 0

private def adaptMidOp {n b a : ℕ} (p : (Fin n → Bool) → ℝ) (u₀ : ℕ) (D : ℝ)
    (SI : Finset (Fin n)) :
    EuclideanSpace ℝ (AdaptIdx n b a) →L[ℝ] EuclideanSpace ℝ (AdaptIdx n b a) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun q : AdaptIdx n b a ↦ match q with
        | Sum.inr _ => 0
        | Sum.inl v =>
          if SI.card = u₀ ∧ v.1.card = b ∧ Disjoint v.1 SI then
            ∑ w ∈ Finset.univ.filter (fun w : {S : Finset (Fin n) // S.card ≤ a} ↦
                w.1.card = a ∧ Disjoint w.1 (SI ∪ v.1)),
              z (Sum.inr w) * (fourierSign p (SI ∪ w.1 ∪ v.1) / D)
          else 0
      map_add' := fun _ _ ↦ by
        ext q; rcases q with v | _
        · change (if SI.card = u₀ ∧ v.1.card = b ∧ Disjoint v.1 SI then _ else (0 : ℝ)) =
            (if SI.card = u₀ ∧ v.1.card = b ∧ Disjoint v.1 SI then _ else 0) +
              (if SI.card = u₀ ∧ v.1.card = b ∧ Disjoint v.1 SI then _ else 0)
          by_cases h : SI.card = u₀ ∧ v.1.card = b ∧ Disjoint v.1 SI <;>
            simp [h, add_mul, Finset.sum_add_distrib]
        · simp
      map_smul' := fun _ _ ↦ by
        ext q; rcases q with v | _
        · change (if SI.card = u₀ ∧ v.1.card = b ∧ Disjoint v.1 SI then _ else (0 : ℝ)) =
            _ * (if SI.card = u₀ ∧ v.1.card = b ∧ Disjoint v.1 SI then _ else 0)
          by_cases h : SI.card = u₀ ∧ v.1.card = b ∧ Disjoint v.1 SI <;>
            simp [h, mul_assoc, Finset.mul_sum]
        · simp }

private lemma adaptMidOp_eBasis_inr {n b a : ℕ} (p : (Fin n → Bool) → ℝ) (u₀ : ℕ) (D : ℝ)
    (SI : Finset (Fin n)) (w₀ : {S : Finset (Fin n) // S.card ≤ a}) :
    adaptMidOp (b := b) (a := a) p u₀ D SI (eBasis (Sum.inr w₀)) =
      if SI.card = u₀ ∧ w₀.1.card = a ∧ Disjoint SI w₀.1 then
        ∑ v ∈ Finset.univ.filter (fun v : {S' : Finset (Fin n) // S'.card ≤ b} ↦
            v.1.card = b ∧ Disjoint v.1 (w₀.1 ∪ SI)),
          (fourierSign p (SI ∪ w₀.1 ∪ v.1) / D) • eBasis (Sum.inl v)
      else 0 := by
  ext q; rcases q with v | w
  · change (if SI.card = u₀ ∧ v.1.card = b ∧ Disjoint v.1 SI then _ else (0 : ℝ)) = _
    by_cases hw : SI.card = u₀ ∧ w₀.1.card = a ∧ Disjoint SI w₀.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h, WithLp.ofLp_sum]
      simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hv : v.1.card = b ∧ Disjoint v.1 (w₀.1 ∪ SI)
      · have hvd := Finset.disjoint_union_right.mp hv.2
        have hv_cond : SI.card = u₀ ∧ v.1.card = b ∧ Disjoint v.1 SI := ⟨hw.1, hv.1, hvd.2⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hv_cond h, Finset.sum_eq_single w₀,
          Finset.sum_eq_single v]
        · simp [eBasis, PiLp.single_eq_same]
        · intro v' _ hne; simp [eBasis, hne]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1, hv.2⟩) hnot
        · intro w' _ hne; simp [eBasis, hne]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2.1,
            Finset.disjoint_union_right.mpr ⟨hw.2.2.symm, hvd.1.symm⟩⟩) hnot
      · have hr0 : ∑ v' ∈ Finset.univ.filter (fun v' : {S' : Finset (Fin n) // S'.card ≤ b} ↦
            v'.1.card = b ∧ Disjoint v'.1 (w₀.1 ∪ SI)),
            fourierSign p (SI ∪ w₀.1 ∪ v'.1) / D *
              (eBasis (Sum.inl v' : AdaptIdx n b a)).ofLp (Sum.inl v) = 0 :=
          Finset.sum_eq_zero fun v' hv' ↦ by
            have hne : v ≠ v' := fun heq ↦ hv (heq ▸ (Finset.mem_filter.mp hv').2)
            simp [eBasis, hne]
        rw [hr0]; split_ifs with hvc <;> [skip; rfl]
        refine Finset.sum_eq_zero fun w' hw' ↦ ?_
        have hne : w' ≠ w₀ := fun heq ↦ by
          subst heq; have hwd := Finset.disjoint_union_right.mp (Finset.mem_filter.mp hw').2.2
          exact hv ⟨hvc.2.1, Finset.disjoint_union_right.mpr ⟨hwd.2.symm, hvc.2.2⟩⟩
        simp [eBasis, hne]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
      split_ifs with hvc <;> [skip; simp]
      refine Finset.sum_eq_zero fun w' hw' ↦ ?_
      have hne : w' ≠ w₀ := fun heq ↦ by
        subst heq; rcases (Finset.mem_filter.mp hw').2 with ⟨hwa, hwd⟩
        exact hw ⟨hvc.1, hwa, (Finset.disjoint_union_right.mp hwd).1.symm⟩
      simp [eBasis, hne]
  · change (0 : ℝ) = _
    by_cases hw : SI.card = u₀ ∧ w₀.1.card = a ∧ Disjoint SI w₀.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h, WithLp.ofLp_sum]; simp [eBasis]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]; rfl

private def adaptOp {n N : ℕ} {uRound : Fin N → ℕ} (p : (Fin n → Bool) → ℝ) (j₀ : Fin N)
    (b a : ℕ) (D : ℝ) (j : Fin N) (Ij : Fin (uRound j) → Fin (2 * n)) :
    EuclideanSpace ℝ (AdaptIdx n b a) →L[ℝ] EuclideanSpace ℝ (AdaptIdx n b a) :=
  if j₀ < j then adaptRightOp (b := b) (a := a) (uRound j) (oddQuerySet Ij)
  else if j < j₀ then adaptLeftOp (b := b) (a := a) (uRound j) (oddQuerySet Ij)
  else adaptMidOp (b := b) (a := a) p (uRound j₀) D (oddQuerySet Ij)

private lemma norm_adaptRightOp_le_one {n b a u : ℕ} (SI : Finset (Fin n)) :
    ‖adaptRightOp (b := b) (a := a) u SI‖ ≤ 1 := by
  refine norm_basisCLM_le_one (fun q ↦ ?_) (fun q₁ q₂ hne ↦ ?_)
  · rcases q with _ | w <;> [simp; (dsimp only; split_ifs <;> [exact norm_eBasis_le_one _; simp])]
  · rcases q₁ with _ | w₁ <;> rcases q₂ with _ | w₂ <;> dsimp only <;> try simp
    split_ifs with h₁ h₂ <;> try simp
    have hw_ne : w₁ ≠ w₂ := fun h ↦ hne (congrArg Sum.inr h)
    have hu_ne : (⟨w₁.1 ∪ SI, h₁.2.2⟩ : {S : Finset (Fin n) // S.card ≤ a}) ≠
        ⟨w₂.1 ∪ SI, h₂.2.2⟩ := fun heq ↦ hw_ne <| Subtype.ext <| by
      have hv : w₁.1 ∪ SI = w₂.1 ∪ SI := congrArg Subtype.val heq
      rw [← Finset.union_sdiff_cancel_right h₁.2.1.symm,
        ← Finset.union_sdiff_cancel_right h₂.2.1.symm, hv]
    rw [inner_eBasis_eBasis]; simp [hu_ne]

private lemma norm_adaptLeftOp_le_one {n b a u : ℕ} (SI : Finset (Fin n)) :
    ‖adaptLeftOp (b := b) (a := a) u SI‖ ≤ 1 := by
  refine norm_basisCLM_le_one (fun q ↦ ?_) (fun q₁ q₂ hne ↦ ?_)
  · rcases q with v | _ <;> [(dsimp only; split_ifs <;> [exact norm_eBasis_le_one _; simp]); simp]
  · rcases q₁ with v₁ | _ <;> rcases q₂ with v₂ | _ <;> dsimp only <;> try simp
    split_ifs with h₁ h₂ <;> try simp
    have hv_ne : v₁ ≠ v₂ := fun h ↦ hne (congrArg Sum.inl h)
    have hs_ne : (⟨v₁.1 \ SI, (Finset.card_le_card Finset.sdiff_subset).trans v₁.2⟩ :
        {S' : Finset (Fin n) // S'.card ≤ b}) ≠
        ⟨v₂.1 \ SI, (Finset.card_le_card Finset.sdiff_subset).trans v₂.2⟩ := fun heq ↦
      hv_ne <| Subtype.ext <| by
        have hv : v₁.1 \ SI = v₂.1 \ SI := congrArg Subtype.val heq
        rw [← Finset.sdiff_union_of_subset h₁.2, ← Finset.sdiff_union_of_subset h₂.2, hv]
    rw [inner_eBasis_eBasis]; simp [hs_ne]

private lemma norm_adaptMidOp_le_one {n b a u₀ : ℕ} (hle_n : u₀ + a + b ≤ n)
    (p : (Fin n → Bool) → ℝ) (SI : Finset (Fin n)) :
    let AB := (n - u₀).choose a * (n - (u₀ + a)).choose b
    let D := Real.sqrt ((AB : ℕ) : ℝ)
    ‖adaptMidOp (b := b) (a := a) p u₀ D SI‖ ≤ 1 := by
  intro AB D
  have hAB_pos : (0 : ℝ) < ((AB : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hD_sq : D ^ 2 = ((AB : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  have hsq : ‖adaptMidOp (b := b) (a := a) p u₀ D SI z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    have hr0 : (∑ w : {S : Finset (Fin n) // S.card ≤ a},
        (adaptMidOp (b := b) (a := a) p u₀ D SI z (Sum.inr w)) ^ 2) = 0 := by simp [adaptMidOp]
    rw [hr0, add_zero]
    by_cases hSI : SI.card = u₀
    · set GoodB := (Finset.univ : Finset {S' : Finset (Fin n) // S'.card ≤ b}).filter
        (fun v ↦ v.1.card = b ∧ Disjoint v.1 SI)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v : {S' : Finset (Fin n) // S'.card ≤ b} ↦ v.1.card = b ∧ Disjoint v.1 SI)]
      have hzero : ∑ v ∈ Finset.univ.filter
          (fun v : {S' : Finset (Fin n) // S'.card ≤ b} ↦ ¬ (v.1.card = b ∧ Disjoint v.1 SI)),
          (adaptMidOp (b := b) (a := a) p u₀ D SI z (Sum.inl v)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          have hnv := (Finset.mem_filter.mp hv).2
          change (if SI.card = u₀ ∧ v.1.card = b ∧ Disjoint v.1 SI then _ else (0 : ℝ)) ^ 2 = 0
          simp [hnv]
      rw [hzero, add_zero]
      have hterm : ∀ v ∈ GoodB,
          (adaptMidOp (b := b) (a := a) p u₀ D SI z (Sum.inl v)) ^ 2 ≤
            ‖z‖ ^ 2 * (((n - (u₀ + b)).choose a : ℕ) : ℝ) / D ^ 2 := fun v hv ↦ by
        rcases (Finset.mem_filter.mp hv).2 with ⟨hvb, hvdisj⟩
        change (if SI.card = u₀ ∧ v.1.card = b ∧ Disjoint v.1 SI then _ else (0 : ℝ)) ^ 2 ≤ _
        simp only [hSI, hvb, hvdisj, and_self, ↓reduceIte]
        set GoodA := Finset.univ.filter (fun w : {S : Finset (Fin n) // S.card ≤ a} ↦
          w.1.card = a ∧ Disjoint w.1 (SI ∪ v.1))
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq GoodA
          (fun w ↦ z (Sum.inr w)) (fun w ↦ fourierSign p (SI ∪ w.1 ∪ v.1) / D)
        have h1 : ∑ w ∈ GoodA, z (Sum.inr w) ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
          linarith [Finset.sum_le_sum_of_subset_of_nonneg (s := GoodA) (Finset.subset_univ _)
            fun w _ _ ↦ sq_nonneg (z (Sum.inr w)),
            Finset.sum_nonneg fun v' (_ : v' ∈ (Finset.univ : Finset _)) ↦
              sq_nonneg (z (Sum.inl v'))]
        have h2 : ∑ w ∈ GoodA, (fourierSign p (SI ∪ w.1 ∪ v.1) / D) ^ 2 =
            (((n - (u₀ + b)).choose a : ℕ) : ℝ) / D ^ 2 := by
          have hcardA : GoodA.card = (n - (u₀ + b)).choose a := by
            rw [card_filter_subtype_eq_choose (SI ∪ v.1),
              Finset.card_union_of_disjoint hvdisj.symm, hSI, hvb]
          rw [Finset.sum_congr rfl fun _ _ ↦ by rw [div_pow, fourierSign_sq], Finset.sum_const,
            nsmul_eq_mul, hcardA, mul_one_div]
        calc (∑ w ∈ GoodA, z (Sum.inr w) * (fourierSign p (SI ∪ w.1 ∪ v.1) / D)) ^ 2
            ≤ (∑ w ∈ GoodA, z (Sum.inr w) ^ 2) *
                (∑ w ∈ GoodA, (fourierSign p (SI ∪ w.1 ∪ v.1) / D) ^ 2) := hcs
          _ ≤ ‖z‖ ^ 2 * ((((n - (u₀ + b)).choose a : ℕ) : ℝ) / D ^ 2) := by
              rw [h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = ‖z‖ ^ 2 * (((n - (u₀ + b)).choose a : ℕ) : ℝ) / D ^ 2 := by ring
      have hcardB : GoodB.card = (n - u₀).choose b := by
        rw [card_filter_subtype_eq_choose SI, hSI]
      have hbinom_eq : (n - u₀).choose b * (n - (u₀ + b)).choose a = AB := by
        rw [show n - (u₀ + b) = (n - u₀) - b by omega, choose_mul_choose_symm (n - u₀) a b,
          ← show n - (u₀ + a) = (n - u₀) - a by omega]
      calc (∑ v ∈ GoodB, (adaptMidOp (b := b) (a := a) p u₀ D SI z (Sum.inl v)) ^ 2)
          ≤ ∑ _ ∈ GoodB, ‖z‖ ^ 2 * (((n - (u₀ + b)).choose a : ℕ) : ℝ) / D ^ 2 :=
            Finset.sum_le_sum hterm
        _ = ‖z‖ ^ 2 * ((((n - u₀).choose b * (n - (u₀ + b)).choose a : ℕ) : ℝ) / D ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcardB, Nat.cast_mul]; ring
        _ = ‖z‖ ^ 2 := by rw [hbinom_eq, hD_sq, div_self hAB_pos.ne', mul_one]
    · have hzero : (∑ v : {S' : Finset (Fin n) // S'.card ≤ b},
          (adaptMidOp (b := b) (a := a) p u₀ D SI z (Sum.inl v)) ^ 2) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by
          change (if SI.card = u₀ ∧ v.1.card = b ∧ Disjoint v.1 SI then _ else (0 : ℝ)) ^ 2 = 0
          simp [hSI]
      rw [hzero]; exact sq_nonneg ‖z‖
  nlinarith [norm_nonneg (adaptMidOp (b := b) (a := a) p u₀ D SI z), norm_nonneg z, hsq]

private lemma norm_adaptOp_le_one {n N : ℕ} {uRound : Fin N → ℕ} (j₀ : Fin N)
    (p : (Fin n → Bool) → ℝ) (hle_n : (∑ j : Fin N, uRound j) ≤ n) :
    let a := ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j₀ < j), uRound j
    let b := ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < j₀), uRound j
    let AB := (n - uRound j₀).choose a * (n - (uRound j₀ + a)).choose b
    let D := Real.sqrt ((AB : ℕ) : ℝ)
    ∀ (j : Fin N) (Ij : Fin (uRound j) → Fin (2 * n)),
      ‖adaptOp p j₀ b a D j Ij‖ ≤ 1 := by
  intro a b AB D j Ij; unfold adaptOp; split_ifs
  · exact norm_adaptRightOp_le_one _
  · exact norm_adaptLeftOp_le_one _
  · have hsum := sum_split_at_index uRound j₀
    exact norm_adaptMidOp_le_one (by omega) p _

private lemma clmFinProd_congr_len {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m₁ m₂ : ℕ} (hm : m₁ = m₂) (F₁ : Fin m₁ → (H →L[ℝ] H)) (F₂ : Fin m₂ → (H →L[ℝ] H))
    (hF : ∀ i : Fin m₁, F₁ i = F₂ ⟨i.val, by omega⟩) (x : H) :
    clmFinProd F₁ x = clmFinProd F₂ x := by subst hm; congr 2; funext i; exact hF i

private lemma clmFinProd_split_at {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ∀ {N : ℕ} (F : Fin N → (H →L[ℝ] H)) (j₀ : Fin N) (x : H),
      clmFinProd F x =
        clmFinProd (fun i : Fin j₀.val ↦ F ⟨i.val, i.isLt.trans j₀.isLt⟩)
          (F j₀ (clmFinProd
            (fun i : Fin (N - 1 - j₀.val) ↦ F ⟨j₀.val + 1 + i.val, by omega⟩) x))
  | 0, _, j₀, _ => Fin.elim0 j₀
  | N + 1, F, j₀, x => by
    cases j₀ using Fin.cases with
    | zero =>
      dsimp only [Fin.val_zero]
      rw [clmFinProd_succ, ContinuousLinearMap.comp_apply, clmFinProd_zero,
        ContinuousLinearMap.id_apply]
      congr 1
      exact clmFinProd_congr_len (m₁ := N) (m₂ := N + 1 - 1 - 0) (by omega)
        (Fin.tail F) (fun i ↦ F ⟨0 + 1 + i.val, by omega⟩)
        (fun i ↦ congrArg F (Fin.ext (by dsimp [Fin.tail]; omega))) x
    | succ j' =>
      rw [clmFinProd_succ, ContinuousLinearMap.comp_apply, clmFinProd_split_at (Fin.tail F) j' x]
      have hcons : (fun i : Fin (j'.val + 1) ↦ F ⟨i.val, i.isLt.trans j'.succ.isLt⟩) =
          Fin.cons (F 0) (fun i : Fin j'.val ↦ Fin.tail F ⟨i.val, i.isLt.trans j'.isLt⟩) := by
        funext i; cases i using Fin.cases <;> rfl
      have hL : clmFinProd (fun i : Fin j'.succ.val ↦ F ⟨i.val, i.isLt.trans j'.succ.isLt⟩) =
          (F 0).comp (clmFinProd
            (fun i : Fin j'.val ↦ Fin.tail F ⟨i.val, i.isLt.trans j'.isLt⟩)) := by
        change clmFinProd (fun i : Fin (j'.val + 1) ↦ F ⟨i.val, i.isLt.trans j'.succ.isLt⟩) = _
        rw [hcons, clmFinProd_succ, Fin.cons_zero, Fin.tail_cons]
      have hR : clmFinProd
          (fun i : Fin (N - 1 - j'.val) ↦ Fin.tail F ⟨j'.val + 1 + i.val, by omega⟩) x =
          clmFinProd
            (fun i : Fin (N + 1 - 1 - j'.succ.val) ↦ F ⟨j'.succ.val + 1 + i.val, by omega⟩) x :=
        clmFinProd_congr_len (m₁ := N - 1 - j'.val) (m₂ := N + 1 - 1 - j'.succ.val)
          (by simp only [Fin.val_succ]; omega) _ _
          (fun i ↦ congrArg F (Fin.ext (by dsimp [Fin.tail]; omega))) x
      rw [hL, ContinuousLinearMap.comp_apply, hR]; rfl

private def cardFull {n m : ℕ} (u : Fin m → ℕ) (S : Fin m → Finset (Fin n)) : Prop :=
  (Finset.univ.biUnion S).card = ∑ i : Fin m, u i

private local instance instDecidableCardFull {n m : ℕ} (u : Fin m → ℕ)
    (S : Fin m → Finset (Fin n)) : Decidable (cardFull u S) :=
  inferInstanceAs (Decidable ((Finset.univ.biUnion S).card = ∑ i : Fin m, u i))

private lemma card_biUnion_le_sum {n m : ℕ} {u : Fin m → ℕ} {S : Fin m → Finset (Fin n)}
    (hle : ∀ i, (S i).card ≤ u i) : (Finset.univ.biUnion S).card ≤ ∑ i : Fin m, u i :=
  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ hle i)

private lemma biUnion_cons_eq {n m : ℕ} (S : Fin (m + 1) → Finset (Fin n)) :
    Finset.univ.biUnion S = S 0 ∪ Finset.univ.biUnion (Fin.tail S) := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Fin.tail]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => exact Or.inl hi
    | succ j => exact Or.inr ⟨j, hi⟩
  · rintro (h0 | ⟨j, hj⟩) <;> [exact ⟨0, h0⟩; exact ⟨j.succ, hj⟩]

private lemma cardFull_cons_iff {n m : ℕ} {u : Fin (m + 1) → ℕ}
    {S : Fin (m + 1) → Finset (Fin n)} (hle : ∀ i, (S i).card ≤ u i) :
    cardFull u S ↔
      (S 0).card = u 0 ∧ cardFull (Fin.tail u) (Fin.tail S) ∧
      Disjoint (S 0) (Finset.univ.biUnion (Fin.tail S)) := by
  have htu : (∑ i : Fin m, u i.succ) = ∑ i : Fin m, Fin.tail u i := rfl
  rw [cardFull, biUnion_cons_eq, Fin.sum_univ_succ, htu,
    card_union_eq_add_iff (hle 0)
      (card_biUnion_le_sum (u := Fin.tail u) (S := Fin.tail S) fun i ↦ hle i.succ),
    cardFull]

private lemma clmFinProd_adaptRightOp {n b a : ℕ} :
    ∀ {m : ℕ} {u : Fin m → ℕ} {S : Fin m → Finset (Fin n)} (_ : ∀ i, (S i).card ≤ u i)
      (w : {T : Finset (Fin n) // T.card ≤ a}),
      clmFinProd (fun i : Fin m ↦ adaptRightOp (b := b) (a := a) (u i) (S i))
          (eBasis (Sum.inr w)) =
        if h : cardFull u S ∧ Disjoint (Finset.univ.biUnion S) w.1 ∧
            (w.1 ∪ Finset.univ.biUnion S).card ≤ a then
          eBasis (Sum.inr ⟨w.1 ∪ Finset.univ.biUnion S, h.2.2⟩)
        else 0
  | 0, u, S, _, w => by simp [show cardFull u S by simp [cardFull], w.2]
  | m + 1, u, S, hle, w => by
    rw [clmFinProd_succ, ContinuousLinearMap.comp_apply]
    have htail : (Fin.tail fun i : Fin (m + 1) ↦ adaptRightOp (b := b) (a := a) (u i) (S i)) =
        fun i : Fin m ↦ adaptRightOp (b := b) (a := a) (Fin.tail u i) (Fin.tail S i) := rfl
    rw [htail, clmFinProd_adaptRightOp (u := Fin.tail u) (S := Fin.tail S) (fun i ↦ hle i.succ) w]
    set U' := Finset.univ.biUnion (Fin.tail S)
    have hunion : (w.1 ∪ U') ∪ S 0 = w.1 ∪ Finset.univ.biUnion S := by
      rw [biUnion_cons_eq]; ext x; simp only [Finset.mem_union]; tauto
    by_cases hprev : cardFull (Fin.tail u) (Fin.tail S) ∧ Disjoint U' w.1 ∧ (w.1 ∪ U').card ≤ a
    · simp only [hprev, and_self, ↓reduceDIte]
      rw [adaptRightOp, basisCLM_eBasis]; dsimp only
      by_cases hfull : cardFull u S ∧ Disjoint (Finset.univ.biUnion S) w.1 ∧
          (w.1 ∪ Finset.univ.biUnion S).card ≤ a
      · rcases (cardFull_cons_iff hle).mp hfull.1 with ⟨hc0, _, hd0⟩
        have hd : Disjoint (S 0) w.1 ∧ Disjoint U' w.1 :=
          Finset.disjoint_union_left.mp (biUnion_cons_eq S ▸ hfull.2.1)
        have hs : (S 0).card = u 0 ∧ Disjoint (S 0) (w.1 ∪ U') ∧
            ((w.1 ∪ U') ∪ S 0).card ≤ a :=
          ⟨hc0, Finset.disjoint_union_right.mpr ⟨hd.1, hd0⟩, hunion.symm ▸ hfull.2.2⟩
        simp only [hs, hfull, and_self, ↓reduceDIte]
        exact congrArg (eBasis ∘ Sum.inr) (Subtype.ext hunion)
      · have hns : ¬ ((S 0).card = u 0 ∧ Disjoint (S 0) (w.1 ∪ U') ∧
            ((w.1 ∪ U') ∪ S 0).card ≤ a) := fun hs ↦ hfull <| by
          rcases Finset.disjoint_union_right.mp hs.2.1 with ⟨hdw, hdU⟩
          refine ⟨(cardFull_cons_iff hle).mpr ⟨hs.1, hprev.1, hdU⟩, ?_, hunion ▸ hs.2.2⟩
          rw [biUnion_cons_eq, Finset.disjoint_union_left]; exact ⟨hdw, hprev.2.1⟩
        simp only [hns, hfull, ↓reduceDIte]
    · have hnfull : ¬ (cardFull u S ∧ Disjoint (Finset.univ.biUnion S) w.1 ∧
          (w.1 ∪ Finset.univ.biUnion S).card ≤ a) := fun hfull ↦ hprev <| by
        rcases (cardFull_cons_iff hle).mp hfull.1 with ⟨_, hgt, _⟩
        have hd : Disjoint (S 0) w.1 ∧ Disjoint U' w.1 :=
          Finset.disjoint_union_left.mp (biUnion_cons_eq S ▸ hfull.2.1)
        have hsub : w.1 ∪ U' ⊆ w.1 ∪ Finset.univ.biUnion S := by
          rw [biUnion_cons_eq]; intro x; simp only [Finset.mem_union]; tauto
        exact ⟨hgt, hd.2, (Finset.card_le_card hsub).trans hfull.2.2⟩
      simp only [hprev, hnfull, ↓reduceDIte, map_zero]

private lemma clmFinProd_adaptLeftOp {n b a : ℕ} :
    ∀ {m : ℕ} {u : Fin m → ℕ} {S : Fin m → Finset (Fin n)} (_ : ∀ i, (S i).card ≤ u i)
      (v : {T : Finset (Fin n) // T.card ≤ b}),
      clmFinProd (fun i : Fin m ↦ adaptLeftOp (b := b) (a := a) (u i) (S i))
          (eBasis (Sum.inl v)) =
        if cardFull u S ∧ Finset.univ.biUnion S ⊆ v.1 then
          eBasis (Sum.inl ⟨v.1 \ Finset.univ.biUnion S,
            (Finset.card_le_card Finset.sdiff_subset).trans v.2⟩)
        else 0
  | 0, u, S, _, _ => by simp [show cardFull u S by simp [cardFull]]
  | m + 1, u, S, hle, v => by
    rw [clmFinProd_succ, ContinuousLinearMap.comp_apply]
    have htail : (Fin.tail fun i : Fin (m + 1) ↦ adaptLeftOp (b := b) (a := a) (u i) (S i)) =
        fun i : Fin m ↦ adaptLeftOp (b := b) (a := a) (Fin.tail u i) (Fin.tail S i) := rfl
    rw [htail, clmFinProd_adaptLeftOp (u := Fin.tail u) (S := Fin.tail S) (fun i ↦ hle i.succ) v]
    set U' := Finset.univ.biUnion (Fin.tail S)
    have hsdiff : (v.1 \ U') \ S 0 = v.1 \ Finset.univ.biUnion S := by
      rw [biUnion_cons_eq]; ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    by_cases hprev : cardFull (Fin.tail u) (Fin.tail S) ∧ U' ⊆ v.1
    · simp only [hprev, and_self, ↓reduceIte]
      rw [adaptLeftOp, basisCLM_eBasis]; dsimp only
      by_cases hfull : cardFull u S ∧ Finset.univ.biUnion S ⊆ v.1
      · rcases (cardFull_cons_iff hle).mp hfull.1 with ⟨hc0, _, hd0⟩
        have hsub : S 0 ⊆ v.1 ∧ U' ⊆ v.1 :=
          Finset.union_subset_iff.mp (biUnion_cons_eq S ▸ hfull.2)
        have hs : (S 0).card = u 0 ∧ S 0 ⊆ v.1 \ U' :=
          ⟨hc0, Finset.subset_sdiff.mpr ⟨hsub.1, hd0⟩⟩
        simp only [hs, hfull, and_self, ↓reduceIte]
        exact congrArg (eBasis ∘ Sum.inl) (Subtype.ext hsdiff)
      · have hns : ¬ ((S 0).card = u 0 ∧ S 0 ⊆ v.1 \ U') := fun hs ↦ hfull <| by
          rcases Finset.subset_sdiff.mp hs.2 with ⟨hsv, hdU⟩
          refine ⟨(cardFull_cons_iff hle).mpr ⟨hs.1, hprev.1, hdU⟩, ?_⟩
          rw [biUnion_cons_eq, Finset.union_subset_iff]; exact ⟨hsv, hprev.2⟩
        simp only [hns, hfull, ↓reduceIte]
    · have hnfull : ¬ (cardFull u S ∧ Finset.univ.biUnion S ⊆ v.1) := fun hfull ↦ hprev <| by
        rcases (cardFull_cons_iff hle).mp hfull.1 with ⟨_, hgt, _⟩
        have hsub : S 0 ⊆ v.1 ∧ U' ⊆ v.1 :=
          Finset.union_subset_iff.mp (biUnion_cons_eq S ▸ hfull.2)
        exact ⟨hgt, hsub.2⟩
      simp only [hprev, hnfull, ↓reduceIte, map_zero]

private lemma cardFull_iff_flat_oddQuerySet {n N : ℕ} {uRound : Fin N → ℕ}
    (I : ∀ j : Fin N, Fin (uRound j) → Fin (2 * n)) :
    let flat : (Σ j : Fin N, Fin (uRound j)) → Fin (2 * n) := fun q ↦ I q.1 q.2
    let S : Fin N → Finset (Fin n) := fun j ↦ oddQuerySet (I j)
    (cardFull uRound S ↔ (oddQuerySet flat).card = ∑ j : Fin N, uRound j) ∧
    (cardFull uRound S → oddQuerySet flat = Finset.univ.biUnion S) := by
  intro flat S
  have hfib_sum : ∀ x : Fin n,
      (Finset.univ.filter (fun q : Σ j, Fin (uRound j) ↦ (flat q).val = x.val)).card =
        ∑ j : Fin N, (Finset.univ.filter (fun r : Fin (uRound j) ↦ (I j r).val = x.val)).card :=
    fun x ↦ by
      have hbij : (Finset.univ.filter (fun q : Σ j, Fin (uRound j) ↦ (flat q).val = x.val)).card =
          ((Finset.univ : Finset (Fin N)).sigma
            (fun j ↦ Finset.univ.filter (fun r : Fin (uRound j) ↦ (I j r).val = x.val))).card := by
        congr 1; ext ⟨j, r⟩; simp [flat]
      rw [hbij, Finset.card_sigma]
  have hsub : oddQuerySet flat ⊆ Finset.univ.biUnion S := fun x hx ↦ by
    rw [mem_oddQuerySet_iff] at hx; rw [Finset.mem_biUnion]; by_contra! hall
    have hev : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        Even (Finset.univ.filter (fun r : Fin (uRound j) ↦ (I j r).val = x.val)).card :=
      fun j hj ↦ Nat.not_odd_iff_even.mp (by simpa [S, mem_oddQuerySet_iff] using hall j hj)
    exact Nat.not_even_iff_odd.mpr hx (hfib_sum x ▸ Finset.even_sum _ hev)
  have hle_j : ∀ j : Fin N, (S j).card ≤ uRound j := fun j ↦ by
    simpa [S] using (card_oddQuerySet_le (I j)).trans_eq (Fintype.card_fin _)
  have hfwd : cardFull uRound S → oddQuerySet flat = Finset.univ.biUnion S := fun hfull ↦ by
    have hsum_eq : ∑ j : Fin N, (S j).card = ∑ j : Fin N, uRound j :=
      le_antisymm (Finset.sum_le_sum fun j _ ↦ hle_j j) (hfull ▸ Finset.card_biUnion_le)
    have hall_eq : ∀ j : Fin N, (S j).card = uRound j := fun j ↦
      (Finset.sum_eq_sum_iff_of_le (fun j' _ ↦ hle_j j')).mp hsum_eq j (Finset.mem_univ j)
    refine Finset.Subset.antisymm hsub fun x hx ↦ ?_
    rcases Finset.mem_biUnion.mp hx with ⟨j₀, _, hxj₀⟩
    rw [mem_oddQuerySet_iff, hfib_sum x, Finset.sum_eq_single j₀]
    · exact mem_oddQuerySet_iff.mp hxj₀
    · intro j _ hne
      have hdisj : Disjoint (S j₀) (S j) := by
        by_contra hnd; rcases Finset.not_disjoint_iff.mp hnd with ⟨y, hy₀, hy⟩
        set U' := (Finset.univ.erase j₀).biUnion S
        have hy_er : y ∈ U' := Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩, hy⟩
        have hsplit : Finset.univ.biUnion S = S j₀ ∪ U' := by
          ext z; simp only [U', Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_erase, and_true]
          exact ⟨fun ⟨k, hk⟩ ↦ if hk0 : k = j₀ then Or.inl (hk0 ▸ hk) else Or.inr ⟨k, hk0, hk⟩,
            fun h ↦ h.elim (fun h0 ↦ ⟨j₀, h0⟩) fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩
        have hlt_u : (S j₀ ∪ U').card < (S j₀).card + U'.card := by
          have hadd := Finset.card_union_add_card_inter (S j₀) U'
          have hipos : 0 < (S j₀ ∩ U').card :=
            Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hy₀, hy_er⟩⟩
          omega
        have hub : (Finset.univ.biUnion S).card < ∑ k : Fin N, (S k).card :=
          calc (Finset.univ.biUnion S).card = (S j₀ ∪ U').card := congrArg Finset.card hsplit
            _ < (S j₀).card + U'.card := hlt_u
            _ ≤ (S j₀).card + ∑ k ∈ Finset.univ.erase j₀, (S k).card :=
                Nat.add_le_add_left Finset.card_biUnion_le _
            _ = ∑ k : Fin N, (S k).card :=
                Finset.add_sum_erase Finset.univ (fun k ↦ (S k).card) (Finset.mem_univ j₀)
        rw [hfull, hsum_eq] at hub; exact lt_irrefl _ hub
      have hx_not : x ∉ S j := Finset.disjoint_left.mp hdisj hxj₀
      have hinj_j := (card_oddQuerySet_eq_iff (I j)).mp
        (by simpa [S, Fintype.card_fin] using hall_eq j)
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ hr; apply hx_not; rw [mem_oddQuerySet_iff]
      have hsing : Finset.univ.filter (fun r' : Fin (uRound j) ↦ (I j r').val = x.val) = {r} := by
        ext r'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ hinj_j.2 (Fin.ext (h.trans hr.symm)), fun h ↦ h ▸ hr⟩
      rw [hsing, Finset.card_singleton]; exact odd_one
    · intro hm; exact absurd (Finset.mem_univ j₀) hm
  exact ⟨⟨fun hg ↦ by rw [hfwd hg]; exact hg,
    fun hc ↦ le_antisymm (card_biUnion_le_sum hle_j) (hc ▸ Finset.card_le_card hsub)⟩, hfwd⟩

/-- Completely bounded $N$-linear binomial-product bound at total degree $u = \sum_j u_j$: for any
pivot round $j_0 \in \mathrm{Fin}\,N$, letting $a = \sum_{j > j_0} u_j$ and
$b = \sum_{j < j_0} u_j$, if $p(x) = T((x, 1^n)^{\otimes u_0}, \dots, (x, 1^n)^{\otimes u_{N-1}})$,
then $\|\widehat{p}_u\|_{\ell_1} \le
\sqrt{\binom{n - u_{j_0}}{a}\binom{n - (u_{j_0} + a)}{b}}\,\|T\|_{\mathrm{cb}}$. -/
theorem fourierLevelL1_le_sqrt_choose_mul_choose_mul_multilinearCBNorm {n N : ℕ}
    {uRound : Fin N → ℕ} (j₀ : Fin N)
    (T : MultilinearMap (RingHom.id ℝ) (fun j : Fin N ↦ (Fin (uRound j) → Fin (2 * n)) → ℝ) ℝ)
    {p : (Fin n → Bool) → ℝ}
    (hp : ∀ x, p x = T (fun j ↦ tensorDiagPow (oracleVec x) (uRound j))) :
    let uTotal := ∑ j : Fin N, uRound j
    let a := ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j₀ < j), uRound j
    let b := ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < j₀), uRound j
    fourierLevelL1 uTotal p ≤
      Real.sqrt ((((n - uRound j₀).choose a * (n - (uRound j₀ + a)).choose b : ℕ) : ℝ)) *
        multilinearCBNorm T := by
  classical
  intro uTotal a b
  rcases lt_or_ge n uTotal with hlt | hle
  · rw [fourierLevelL1_eq_zero_of_gt_card (by simpa using hlt)]
    exact mul_nonneg (Real.sqrt_nonneg _) (multilinearCBNorm_nonneg T)
  · have hsum := sum_split_at_index uRound j₀
    set AB := (n - uRound j₀).choose a * (n - (uRound j₀ + a)).choose b
    set D := Real.sqrt ((AB : ℕ) : ℝ)
    have hD : 0 < D := Real.sqrt_pos.mpr
      (by exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
    have hemp_b : (∅ : Finset (Fin n)).card ≤ b := by simp
    have hemp_a : (∅ : Finset (Fin n)).card ≤ a := by simp
    refine fourierLevelL1_le_mul_multilinearCBNorm_of_inner T
      (X := fun j Ij ↦ adaptOp p j₀ b a D j Ij) (norm_adaptOp_le_one j₀ p hle)
      (eBasis (Sum.inl ⟨∅, hemp_b⟩ : AdaptIdx n b a))
      (eBasis (Sum.inr ⟨∅, hemp_a⟩ : AdaptIdx n b a))
      (norm_eBasis_le_one _) (norm_eBasis_le_one _)
      (fun I ↦ oddQuerySet (fun q : Σ j : Fin N, Fin (uRound j) ↦ I q.1 q.2)) p hD
      (fourierCoeff_eq_sum_oddQuerySet_of_tensorDiagPow T hp) fun I ↦ ?_
    rw [clmFinProd_split_at (fun j ↦ adaptOp p j₀ b a D j (I j)) j₀]
    let embL : Fin j₀.val ↪ Fin N := ⟨fun i ↦ ⟨i.val, i.isLt.trans j₀.isLt⟩,
      fun i₁ i₂ h ↦ by
        dsimp only at h
        have hv := congrArg Fin.val h
        exact Fin.ext hv⟩
    let embR : Fin (N - 1 - j₀.val) ↪ Fin N := ⟨fun i ↦ ⟨j₀.val + 1 + i.val, by omega⟩,
      fun i₁ i₂ h ↦ by
        dsimp only at h
        have hv : j₀.val + 1 + i₁.val = j₀.val + 1 + i₂.val := congrArg Fin.val h
        exact Fin.ext (by omega)⟩
    have hembL_val : ∀ i, (embL i).val = i.val := fun _ ↦ rfl
    have hembR_val : ∀ i, (embR i).val = j₀.val + 1 + i.val := fun _ ↦ rfl
    set uL : Fin j₀.val → ℕ := fun i ↦ uRound (embL i)
    set SL : Fin j₀.val → Finset (Fin n) := fun i ↦ oddQuerySet (I (embL i))
    set uR : Fin (N - 1 - j₀.val) → ℕ := fun i ↦ uRound (embR i)
    set SR : Fin (N - 1 - j₀.val) → Finset (Fin n) := fun i ↦ oddQuerySet (I (embR i))
    have hleL : ∀ i, (SL i).card ≤ uL i := fun i ↦
      (card_oddQuerySet_le (I (embL i))).trans_eq (Fintype.card_fin _)
    have hleR : ∀ i, (SR i).card ≤ uR i := fun i ↦
      (card_oddQuerySet_le (I (embR i))).trans_eq (Fintype.card_fin _)
    have hsumL : ∑ i : Fin j₀.val, uL i = b := by
      have hmap : Finset.univ.map embL = Finset.univ.filter (fun j : Fin N ↦ j < j₀) := by
        ext j; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter,
          Fin.lt_def, Fin.ext_iff, hembL_val]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩⟩
      dsimp only [b]; rw [← hmap, Finset.sum_map]
    have hsumR : ∑ i : Fin (N - 1 - j₀.val), uR i = a := by
      have hmap : Finset.univ.map embR = Finset.univ.filter (fun j : Fin N ↦ j₀ < j) := by
        ext j; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter,
          Fin.lt_def, Fin.ext_iff, hembR_val]
        exact ⟨fun ⟨i, hi⟩ ↦ by omega,
          fun hj ↦ ⟨⟨j.val - (j₀.val + 1), by have := j.isLt; omega⟩, by dsimp only; omega⟩⟩
      dsimp only [a]; rw [← hmap, Finset.sum_map]
    have hopL : (fun i : Fin j₀.val ↦ adaptOp p j₀ b a D (embL i) (I (embL i))) =
        fun i ↦ adaptLeftOp (b := b) (a := a) (uL i) (SL i) := funext fun i ↦ by
      have hlt : embL i < j₀ := Fin.lt_def.mpr i.isLt
      simp [adaptOp, hlt, not_lt_of_gt hlt, uL, SL]
    have hopR : (fun i : Fin (N - 1 - j₀.val) ↦ adaptOp p j₀ b a D (embR i) (I (embR i))) =
        fun i ↦ adaptRightOp (b := b) (a := a) (uR i) (SR i) := funext fun i ↦ by
      have hgt : j₀ < embR i := Fin.lt_def.mpr (by rw [hembR_val]; omega)
      simp [adaptOp, hgt, uR, SR]
    have hopM : adaptOp p j₀ b a D j₀ (I j₀) =
        adaptMidOp (b := b) (a := a) p (uRound j₀) D (oddQuerySet (I j₀)) := by simp [adaptOp]
    change inner ℝ (eBasis (Sum.inl ⟨∅, hemp_b⟩))
      (clmFinProd (fun i : Fin j₀.val ↦ adaptOp p j₀ b a D (embL i) (I (embL i)))
        (adaptOp p j₀ b a D j₀ (I j₀)
          (clmFinProd (fun i : Fin (N - 1 - j₀.val) ↦ adaptOp p j₀ b a D (embR i) (I (embR i)))
            (eBasis (Sum.inr ⟨∅, hemp_a⟩))))) = _
    rw [hopL, hopR, hopM, clmFinProd_adaptRightOp hleR ⟨∅, hemp_a⟩]
    set UR := Finset.univ.biUnion SR
    set UL := Finset.univ.biUnion SL
    set S0 := oddQuerySet (I j₀)
    have hall_union : (S0 ∪ UR) ∪ UL = Finset.univ.biUnion (fun j ↦ oddQuerySet (I j)) := by
      ext z; simp only [UR, UL, S0, SR, SL, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      refine ⟨?_, fun ⟨j, hj⟩ ↦ ?_⟩
      · rintro ((h0 | ⟨i, hi⟩) | ⟨i, hi⟩) <;>
          [exact ⟨j₀, h0⟩; exact ⟨embR i, hi⟩; exact ⟨embL i, hi⟩]
      · rcases lt_trichotomy j.val j₀.val with hlt | heq | hgt
        · exact Or.inr ⟨⟨j.val, hlt⟩, hj⟩
        · exact Or.inl (Or.inl (Fin.ext heq ▸ hj))
        · have hjlt := j.isLt
          exact Or.inl (Or.inr ⟨⟨j.val - (j₀.val + 1), by omega⟩,
            (show embR ⟨j.val - (j₀.val + 1), by omega⟩ = j from
              Fin.ext (by rw [hembR_val]; dsimp only; omega)).symm ▸ hj⟩)
    have hcf_split : cardFull uRound (fun j ↦ oddQuerySet (I j)) ↔
        cardFull uR SR ∧ S0.card = uRound j₀ ∧ Disjoint S0 UR ∧
        cardFull uL SL ∧ Disjoint UL (UR ∪ S0) := by
      have hc0 : S0.card ≤ uRound j₀ :=
        (card_oddQuerySet_le (I j₀)).trans_eq (Fintype.card_fin _)
      have hcR : UR.card ≤ a := hsumR ▸ card_biUnion_le_sum hleR
      have hcL : UL.card ≤ b := hsumL ▸ card_biUnion_le_sum hleL
      have h0R : (S0 ∪ UR).card ≤ uRound j₀ + a :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add hc0 hcR)
      rw [cardFull, ← hall_union, ← hsum, card_union_eq_add_iff h0R hcL,
        card_union_eq_add_iff hc0 hcR, cardFull, cardFull, hsumR, hsumL,
        disjoint_comm (a := S0 ∪ UR), Finset.union_comm S0 UR]
      tauto
    rcases cardFull_iff_flat_oddQuerySet I with ⟨hflat_iff, hflat_eq⟩
    by_cases hflat : (oddQuerySet (fun q : Σ j : Fin N, Fin (uRound j) ↦ I q.1 q.2)).card = uTotal
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hflat h]
      rcases hcf_split.mp (hflat_iff.mpr hflat) with ⟨hcfR, hc0, hd0R, hcfL, hdL⟩
      have hUR_a : UR.card = a := hcfR.trans hsumR
      have hR_ok : cardFull uR SR ∧ Disjoint UR (⟨∅, hemp_a⟩ : {S // S.card ≤ a}).1 ∧
          ((⟨∅, hemp_a⟩ : {S // S.card ≤ a}).1 ∪ UR).card ≤ a :=
        ⟨hcfR, Finset.disjoint_empty_right UR, by simp [hUR_a]⟩
      simp only [hR_ok, and_self, ↓reduceDIte]
      rw [adaptMidOp_eBasis_inr]
      simp only [Finset.empty_union]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hc0, hUR_a, hd0R⟩ h, map_sum, inner_sum]
      have hUL_b : UL.card = b := hcfL.trans hsumL
      set v₀ : {S' : Finset (Fin n) // S'.card ≤ b} := ⟨UL, hUL_b.le⟩
      rw [Finset.sum_eq_single v₀]
      · rw [map_smul, real_inner_smul_right, clmFinProd_adaptLeftOp hleL v₀,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcfL, Finset.Subset.rfl⟩ h]
        have he_eq : (⟨v₀.1 \ Finset.univ.biUnion SL,
            (Finset.card_le_card Finset.sdiff_subset).trans v₀.2⟩ :
            {S' : Finset (Fin n) // S'.card ≤ b}) = ⟨∅, hemp_b⟩ :=
          Subtype.ext (Finset.sdiff_self UL)
        rw [he_eq, inner_eBasis_eBasis, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one,
          hflat_eq (hflat_iff.mpr hflat), ← hall_union]
      · intro v _ hne
        rw [map_smul, real_inner_smul_right, clmFinProd_adaptLeftOp hleL v]
        split_ifs with hv_sub <;> [skip; simp]
        rw [inner_eBasis_eBasis]
        have hne_e : (Sum.inl ⟨v.1 \ Finset.univ.biUnion SL,
            (Finset.card_le_card Finset.sdiff_subset).trans v.2⟩ : AdaptIdx n b a) ≠
            Sum.inl ⟨∅, hemp_b⟩ := fun heq ↦
          hne (Subtype.ext (Finset.Subset.antisymm
            (Finset.sdiff_eq_empty_iff_subset.mp (congrArg Subtype.val (Sum.inl.inj heq)))
            hv_sub.2))
        simp [hne_e.symm]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUL_b, hdL⟩) hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hflat]
      by_cases hR : cardFull uR SR ∧ Disjoint UR (⟨∅, hemp_a⟩ : {S // S.card ≤ a}).1 ∧
          ((⟨∅, hemp_a⟩ : {S // S.card ≤ a}).1 ∪ UR).card ≤ a
      · simp only [hR, and_self, ↓reduceDIte]
        rw [adaptMidOp_eBasis_inr]
        simp only [Finset.empty_union]
        split_ifs with hmid <;> [skip; simp]
        rw [map_sum, inner_sum]
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        rw [map_smul, real_inner_smul_right, clmFinProd_adaptLeftOp hleL v]
        split_ifs with hv_sub <;> [skip; simp]
        exfalso; apply hflat; apply hflat_iff.mp; apply hcf_split.mpr
        have hUL_b : UL.card = b := hv_sub.1.trans hsumL
        rcases (Finset.mem_filter.mp hv).2 with ⟨hvb, hvd⟩
        have hv_eq : UL = v.1 := Finset.eq_of_subset_of_card_le hv_sub.2 (by omega)
        exact ⟨hR.1, hmid.1, hmid.2.2, hv_sub.1, hv_eq ▸ hvd⟩
      · simp only [hR, ↓reduceDIte, map_zero, inner_zero_right]

private lemma sum_symmRoundQueries {r : ℕ} (tRound : Fin r → ℕ) :
    ∑ j : Fin (2 * r), symmRoundQueries tRound j = 2 * ∑ s : Fin r, tRound s := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * r) ↦ j.val < r),
    Nat.two_mul (∑ s : Fin r, tRound s)]
  congr 1
  · refine Finset.sum_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ by have hv := congrArg Fin.val h; exact Fin.ext hv)
      (fun s _ ↦ ⟨⟨s.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, Fin.ext rfl⟩)
      (fun j hj ↦ symmRoundQueries_apply_lt tRound (Finset.mem_filter.mp hj).2)
  · refine Finset.sum_bij
      (fun j hj ↦ (⟨2 * r - 1 - j.val, by
        have := not_lt.mp (Finset.mem_filter.mp hj).2; omega⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have hv : 2 * r - 1 - j₁.val = 2 * r - 1 - j₂.val := congrArg Fin.val h
        have := j₁.isLt; have := j₂.isLt; exact Fin.ext (by omega))
      (fun s _ ↦ ⟨⟨2 * r - 1 - s.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩,
        Fin.ext (by simp; omega)⟩)
      (fun j hj ↦ symmRoundQueries_apply_ge tRound (not_lt.mp (Finset.mem_filter.mp hj).2))

private lemma avg_pow_add_le_mul_pow {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (((a + b : ℕ) : ℝ) / 2) ^ (a + b) ≤ (a : ℝ) ^ a * (b : ℝ) ^ b := by
  have hx : (0 : ℝ) < a := by positivity
  have hy : (0 : ℝ) < b := by positivity
  have havg : (0 : ℝ) < ((a + b : ℕ) : ℝ) / 2 := by positivity
  have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hy.le)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * (a : ℝ) + (1 / 2 : ℝ) * (b : ℝ) = ((a + b : ℕ) : ℝ) / 2 by
    push_cast; ring] at hconv
  have hexp := Real.exp_le_exp.mpr (show ((a + b : ℕ) : ℝ) * Real.log (((a + b : ℕ) : ℝ) / 2) ≤
    (a : ℝ) * Real.log a + (b : ℝ) * Real.log b by linarith)
  rwa [Real.exp_nat_mul, Real.exp_log havg, Real.exp_add, Real.exp_nat_mul, Real.exp_log hx,
    Real.exp_nat_mul, Real.exp_log hy] at hexp

private lemma choose_mul_choose_le_two_mul_exp_div_pow (n : ℕ) {a b : ℕ} (hab : 1 ≤ a + b) :
    (((n.choose a * n.choose b : ℕ) : ℝ)) ≤
      (2 * Real.exp 1 * (n : ℝ) / ((a + b : ℕ) : ℝ)) ^ (a + b) := by
  have hen_nn : 0 ≤ Real.exp 1 * (n : ℝ) := by positivity
  rw [Nat.cast_mul]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.zero_add] at hab ⊢
    exact (Real.choose_le_exp_mul_div_pow n hab).trans
      (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg b)) b)
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.add_zero]
      exact (Real.choose_le_exp_mul_div_pow n ha).trans
        (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg a)) a)
    · have hinv : 1 / ((a : ℝ) ^ a * (b : ℝ) ^ b) ≤ (2 / ((a + b : ℕ) : ℝ)) ^ (a + b) := by
        refine (one_div_le_one_div_of_le (by positivity) (avg_pow_add_le_mul_pow ha hb)).trans_eq ?_
        rw [one_div, ← inv_pow, inv_div]
      calc (n.choose a : ℝ) * (n.choose b : ℝ)
          ≤ (Real.exp 1 * (n : ℝ) / (a : ℝ)) ^ a * (Real.exp 1 * (n : ℝ) / (b : ℝ)) ^ b :=
            mul_le_mul (Real.choose_le_exp_mul_div_pow n ha)
              (Real.choose_le_exp_mul_div_pow n hb) (by positivity) (by positivity)
        _ = (Real.exp 1 * (n : ℝ)) ^ (a + b) * (1 / ((a : ℝ) ^ a * (b : ℝ) ^ b)) := by
            rw [div_pow, div_pow, pow_add]; ring
        _ ≤ (Real.exp 1 * (n : ℝ)) ^ (a + b) * (2 / ((a + b : ℕ) : ℝ)) ^ (a + b) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (2 * Real.exp 1 * (n : ℝ) / ((a + b : ℕ) : ℝ)) ^ (a + b) := by
            rw [← mul_pow]; congr 1; ring

/-- Binomial-product degree-$2t$ Fourier growth bound for a `BoundedAdaptivityQQA` around any
round index $j_0 \in \mathrm{Fin}(2r)$ of the unfolded symmetric schedule $\widetilde{t}$. -/
theorem BoundedAdaptivityQQA.fourierLevelL1_two_mul_le_sqrt_choose_mul_choose {n r : ℕ}
    {tRound : Fin r → ℕ} (A : BoundedAdaptivityQQA n r tRound) (j₀ : Fin (2 * r)) :
    let t := ∑ s : Fin r, tRound s
    let u₀ := symmRoundQueries tRound j₀
    let a := ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r) ↦ j₀ < j), symmRoundQueries tRound j
    let b := ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r) ↦ j < j₀), symmRoundQueries tRound j
    fourierLevelL1 (2 * t) A.acceptProb ≤
      Real.sqrt ((((n - u₀).choose a * (n - (u₀ + a)).choose b : ℕ) : ℝ)) := by
  intro t u₀ a b
  rcases A.exists_cb_multilinear with ⟨T, hT, hcb⟩
  have hbound := fourierLevelL1_le_sqrt_choose_mul_choose_mul_multilinearCBNorm j₀ T hT
  dsimp only at hbound; rw [sum_symmRoundQueries tRound] at hbound
  exact hbound.trans ((mul_le_mul_of_nonneg_left hcb (Real.sqrt_nonneg _)).trans_eq (mul_one _))

/-- Top-level Fourier growth bound for quantum query algorithms with bounded adaptivity: for an
$r$-round algorithm ($1 \le r$) making $t = \sum_s t_s \ge 1$ total queries with maximum parallel
round size $t_{\max} = \max_s t_s$,
$\|\widehat{p}_{2t}\|_{\ell_1} \le (2 e n / (2t - t_{\max}))^{t - t_{\max}/2}$. -/
theorem BoundedAdaptivityQQA.fourierLevelL1_two_mul_le {n r : ℕ} (hr : 1 ≤ r)
    {tRound : Fin r → ℕ} (ht : 1 ≤ ∑ s : Fin r, tRound s)
    (A : BoundedAdaptivityQQA n r tRound) :
    let t := ∑ s : Fin r, tRound s
    let tMax := Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)) tRound
    fourierLevelL1 (2 * t) A.acceptProb ≤
      (2 * Real.exp 1 * (n : ℝ) / ((2 * t - tMax : ℕ) : ℝ)) ^
        ((t : ℝ) - (tMax : ℝ) / 2) := by
  intro t tMax
  have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)
  rcases Finset.exists_mem_eq_sup' hne tRound with ⟨s₀, _, hs₀⟩
  let j₀ : Fin (2 * r) := ⟨s₀.val, by omega⟩
  have hu₀ : symmRoundQueries tRound j₀ = tMax :=
    (symmRoundQueries_apply_lt tRound s₀.isLt).trans hs₀.symm
  have htMax_le : tMax ≤ t := Finset.sup'_le hne tRound fun s _ ↦
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
  set a := ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r) ↦ j₀ < j), symmRoundQueries tRound j
  set b := ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r) ↦ j < j₀), symmRoundQueries tRound j
  have hab : a + b = 2 * t - tMax := by
    have hsplit := sum_split_at_index (symmRoundQueries tRound) j₀
    rw [hu₀, sum_symmRoundQueries tRound] at hsplit; omega
  set B : ℝ := 2 * Real.exp 1 * (n : ℝ) / ((2 * t - tMax : ℕ) : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  have hprod_le : ((((n - tMax).choose a * (n - (tMax + a)).choose b : ℕ) : ℝ)) ≤
      B ^ (2 * t - tMax) := by
    have hmon : (n - tMax).choose a * (n - (tMax + a)).choose b ≤ n.choose a * n.choose b :=
      Nat.mul_le_mul (Nat.choose_le_choose a (Nat.sub_le n tMax))
        (Nat.choose_le_choose b (Nat.sub_le n (tMax + a)))
    exact (Nat.cast_le.mpr hmon).trans
      ((choose_mul_choose_le_two_mul_exp_div_pow n (by omega)).trans_eq (by rw [hab]))
  have hbin := A.fourierLevelL1_two_mul_le_sqrt_choose_mul_choose j₀
  dsimp only at hbin; rw [hu₀] at hbin
  have hexp_eq : ((2 * t - tMax : ℕ) : ℝ) * (1 / 2 : ℝ) = (t : ℝ) - (tMax : ℝ) / 2 := by
    rw [Nat.cast_sub (show tMax ≤ 2 * t by omega), Nat.cast_mul, Nat.cast_ofNat]; ring
  calc fourierLevelL1 (2 * t) A.acceptProb
      ≤ Real.sqrt ((((n - tMax).choose a * (n - (tMax + a)).choose b : ℕ) : ℝ)) := hbin
    _ ≤ Real.sqrt (B ^ (2 * t - tMax)) := Real.sqrt_le_sqrt hprod_le
    _ = B ^ ((t : ℝ) - (tMax : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast B (2 * t - tMax),
          ← Real.rpow_mul hB_nn, hexp_eq]

end Papers.arxiv_2609_05201
