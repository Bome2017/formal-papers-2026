module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binghui Peng,
   "A Resolution of the SS--RS--GD Inequalities", arXiv:2607.22620 (v1),
   https://arxiv.org/abs/2607.22620. Original paper copyright (c) 2026 Binghui Peng,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2607_22620.Operators

/-!
# Proof of the Random-Reshuffle vs. Gradient-Descent Spectral-Norm Inequality

This module proves that the random-reshuffle versus full-batch gradient descent spectral-norm
inequality $\|W_{\mathrm{RS}}\| \le \|W_{\mathrm{GD}}\|$ holds across every epoch count $K \ge 1$,
component count $n \ge 2$, and matrix dimension whenever the symmetric component matrices $A_i$
satisfy the dimension-free and epoch-free conditioning bound
$\bigl(1 - \frac{1}{4n^2 + 1}\bigr) I \preceq A_i \preceq I$.

The argument proceeds by:
1. Expanding the single-epoch shuffled near-identity product
   $\widetilde{R} = \frac{1}{n!} \sum_{\sigma \in \mathfrak{S}_n}
     \prod_{j=0}^{n-1} (I + X_{\sigma(j)})$
   into normalized elementary symmetric matrix words $E_k(X)$ over injective $k$-tuples, isolating
   the linear and quadratic terms $T = -\sum_i X_i$ and $Q = \sum_i X_i^2$.
2. Establishing the operator inequality $T^2 \preceq \|T\| T$ for positive-semidefinite $T$,
   bounding quadratic forms of words of length $k \ge 3$ by Cauchy--Schwarz and AM--GM, proving the
   sharp finite-sum tail bound $\sum_{k=3}^n \frac{(n-1)_{k-1}}{k!} \delta^{k-2} < \frac{1}{24}$
   for $0 \le \delta \le \frac{1}{4n^2}$, and bounding $\|\widetilde{R} - I\| \le (1 + \delta)^n - 1
   \le e^{1/(4n)} - 1 < 1$ to get $\widetilde{R} \succ 0$ and $0 \preceq \widetilde{R} \preceq I$.
3. Normalizing $C_i = \rho^{-1} A_i = I + X_i$ with $\rho = \|G\|$ to deduce the single-epoch bound
   $0 \preceq R \preceq \rho^n I$ and $\|R\| \le \|G\|^n = \|G^n\|$, then raising to the $K$-th
   power to conclude $\|W_{\mathrm{RS}}\| \le \|W_{\mathrm{GD}}\|$, complemented by an explicit
   non-commuting $2 \times 2$ positive-definite witness in the conditioned regime.

## Main declarations

* `Papers.arxiv_2607_22620.shufElemSymm`, `Papers.arxiv_2607_22620.shufElemSymm_def`,
  `Papers.arxiv_2607_22620.shufElemSymm_zero`,
  `Papers.arxiv_2607_22620.shufElemSymm_eq_zero_of_lt`,
  `Papers.arxiv_2607_22620.shufElemSymm_one`, `Papers.arxiv_2607_22620.shufElemSymm_two`:
  normalized shuffled elementary symmetric matrix words $E_k(X)$ and low-degree evaluations.
* `Papers.arxiv_2607_22620.shufAvg_one_add`, `Papers.arxiv_2607_22620.one_sub_shufAvg_one_add`:
  shuffled near-identity expansion $\widetilde{R} = I + \sum_{k=1}^n E_k(X)$ and low-order isolation
  $I - \widetilde{R} = T + \frac{1}{2}(Q - T^2) - \sum_{k=3}^n E_k(X)$.
* `Papers.arxiv_2607_22620.IsSymm.posDef_one_add_of_l2_opNorm_lt_one`,
  `Papers.arxiv_2607_22620.IsSymm.one_add_nonneg_of_l2_opNorm_lt_one`,
  `Papers.arxiv_2607_22620.sq_le_smul_of_nonneg_of_le_smul_one`,
  `Papers.arxiv_2607_22620.sq_le_l2_opNorm_smul_of_nonneg`,
  `Papers.arxiv_2607_22620.dotProduct_sub_half_sq_mulVec_ge`: positive-definiteness of near-identity
  symmetric perturbations and quadratic-form bounds from $T^2 \preceq \|T\| T$.
* `Papers.arxiv_2607_22620.abs_dotProduct_word_mulVec_le`,
  `Papers.arxiv_2607_22620.abs_dotProduct_shufElemSymm_mulVec_le`,
  `Papers.arxiv_2607_22620.sum_abs_dotProduct_shufElemSymm_mulVec_le`: Cauchy--Schwarz and AM--GM
  quadratic-form bounds on degree-$k$ words and $E_k(X)$.
* `Papers.arxiv_2607_22620.sum_descFactorial_div_factorial_mul_pow_lt_one_div_twenty_four`,
  `Papers.arxiv_2607_22620.sum_descFactorial_div_factorial_mul_pow_lt_one_div_four`: sharp
  $< \frac{1}{24}$ and $< \frac{1}{4}$ upper bounds on the high-order tail sum for
  $0 \le \delta \le \frac{1}{4n^2}$.
* `Papers.arxiv_2607_22620.norm_shufElemSymm_le`,
  `Papers.arxiv_2607_22620.norm_shufAvg_one_add_sub_one_le`,
  `Papers.arxiv_2607_22620.one_add_pow_sub_one_le_exp_sub_one`,
  `Papers.arxiv_2607_22620.exp_one_div_four_mul_sub_one_lt_one`,
  `Papers.arxiv_2607_22620.posDef_shufAvg_one_add`,
  `Papers.arxiv_2607_22620.shufAvg_one_add_bounds`: norm perturbation bounds, strict
  positive-definiteness $\widetilde{R} \succ 0$, and the near-identity shuffled AM--GM bounds
  $0 \preceq \widetilde{R} \preceq I$.
* `Papers.arxiv_2607_22620.rsGdEta`, `Papers.arxiv_2607_22620.rsGdEta_def`,
  `Papers.arxiv_2607_22620.rsGdEta_mem_Ioc`, `Papers.arxiv_2607_22620.rsGdEta_div_one_sub`,
  `Papers.arxiv_2607_22620.shufAvg_loewner_bounds_of_rsGdEta`,
  `Papers.arxiv_2607_22620.norm_shufAvg_le_norm_gradAvg_pow`,
  `Papers.arxiv_2607_22620.norm_shufAvg_le_norm_pow_gradAvg`,
  `Papers.arxiv_2607_22620.norm_randomReshuffleOp_le_gradDescentOp`,
  `Papers.arxiv_2607_22620.rsGd_inequality_holds`,
  `Papers.arxiv_2607_22620.exists_noncomm_posDef_rsGdEta_two`: conditioning constant
  $\eta_n^{\mathrm{RS\text{-}GD}} = \frac{1}{4n^2+1}$, single-epoch Loewner and spectral bounds,
  the $K$-epoch RS--GD spectral-norm inequality, and a concrete non-commuting $2 \times 2$ witness.

## Source correspondence

* `arXiv:2607.22620v1`, Theorem 3: `Papers.arxiv_2607_22620.rsGdEta`,
  `Papers.arxiv_2607_22620.norm_randomReshuffleOp_le_gradDescentOp`,
  `Papers.arxiv_2607_22620.rsGd_inequality_holds`,
  `Papers.arxiv_2607_22620.exists_noncomm_posDef_rsGdEta_two`.
* `arXiv:2607.22620v1`, Section 4.1 (eqs. (9)--(10)): `Papers.arxiv_2607_22620.rsGdEta_div_one_sub`,
  `Papers.arxiv_2607_22620.shufAvg_loewner_bounds_of_rsGdEta`,
  `Papers.arxiv_2607_22620.norm_shufAvg_le_norm_gradAvg_pow`,
  `Papers.arxiv_2607_22620.norm_shufAvg_le_norm_pow_gradAvg`.
* `arXiv:2607.22620v1`, Lemma 7 (eqs. (11)--(14)): `Papers.arxiv_2607_22620.shufElemSymm`,
  `Papers.arxiv_2607_22620.shufElemSymm_one`, `Papers.arxiv_2607_22620.shufElemSymm_two`,
  `Papers.arxiv_2607_22620.shufAvg_one_add`, `Papers.arxiv_2607_22620.one_sub_shufAvg_one_add`,
  `Papers.arxiv_2607_22620.IsSymm.posDef_one_add_of_l2_opNorm_lt_one`,
  `Papers.arxiv_2607_22620.sq_le_l2_opNorm_smul_of_nonneg`,
  `Papers.arxiv_2607_22620.dotProduct_sub_half_sq_mulVec_ge`,
  `Papers.arxiv_2607_22620.abs_dotProduct_word_mulVec_le`,
  `Papers.arxiv_2607_22620.abs_dotProduct_shufElemSymm_mulVec_le`,
  `Papers.arxiv_2607_22620.sum_abs_dotProduct_shufElemSymm_mulVec_le`,
  `Papers.arxiv_2607_22620.sum_descFactorial_div_factorial_mul_pow_lt_one_div_four`,
  `Papers.arxiv_2607_22620.norm_shufElemSymm_le`,
  `Papers.arxiv_2607_22620.norm_shufAvg_one_add_sub_one_le`,
  `Papers.arxiv_2607_22620.one_add_pow_sub_one_le_exp_sub_one`,
  `Papers.arxiv_2607_22620.exp_one_div_four_mul_sub_one_lt_one`,
  `Papers.arxiv_2607_22620.posDef_shufAvg_one_add`,
  `Papers.arxiv_2607_22620.shufAvg_one_add_bounds`.
* `arXiv:2607.22620v1`, Remark 8:
  `Papers.arxiv_2607_22620.sum_descFactorial_div_factorial_mul_pow_lt_one_div_twenty_four`.
-/

public section

namespace Papers.arxiv_2607_22620

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### Shuffled Elementary Symmetric Matrix Words and Near-Identity Expansion -/

section ShufElemSymm

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Normalized shuffled elementary symmetric matrix polynomial
$E_k(X) = \frac{1}{k!} \sum_{f : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,n}
  X_{f(0)} X_{f(1)} \cdots X_{f(k-1)}$
summing ordered matrix products over all injective `k`-tuples in `Fin n`. -/
noncomputable def shufElemSymm (X : Fin n → Matrix ι ι ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  (k.factorial : ℝ)⁻¹ • ∑ f : Fin k ↪ Fin n, (List.ofFn fun j : Fin k ↦ X (f j)).prod

/-- Definitional expansion of `Papers.arxiv_2607_22620.shufElemSymm`. -/
theorem shufElemSymm_def (X : Fin n → Matrix ι ι ℝ) (k : ℕ) :
    shufElemSymm X k =
      (k.factorial : ℝ)⁻¹ • ∑ f : Fin k ↪ Fin n, (List.ofFn fun j : Fin k ↦ X (f j)).prod := by
  rfl

/-- At degree `0`, `shufElemSymm X 0` is the identity matrix. -/
@[simp]
theorem shufElemSymm_zero (X : Fin n → Matrix ι ι ℝ) : shufElemSymm X 0 = 1 := by
  have : Subsingleton (Fin 0 ↪ Fin n) := ⟨fun f g ↦ by ext j; exact Fin.elim0 j⟩
  let f₀ : Fin 0 ↪ Fin n := ⟨Fin.elim0, fun j ↦ Fin.elim0 j⟩
  rw [shufElemSymm_def, Fintype.sum_subsingleton _ f₀]
  simp

/-- When `n < k`, there are no injective maps `Fin k ↪ Fin n`, so `shufElemSymm X k = 0`. -/
theorem shufElemSymm_eq_zero_of_lt (X : Fin n → Matrix ι ι ℝ) {k : ℕ} (h : n < k) :
    shufElemSymm X k = 0 := by
  have : IsEmpty (Fin k ↪ Fin n) := ⟨fun f ↦
    Nat.not_le_of_lt h (by simpa using Fintype.card_le_of_injective f f.injective)⟩
  simp [shufElemSymm_def]

/-- At degree `1`, `shufElemSymm X 1` equals the sum `∑ i, X i`. -/
theorem shufElemSymm_one (X : Fin n → Matrix ι ι ℝ) :
    shufElemSymm X 1 = ∑ i : Fin n, X i := by
  let e : (Fin 1 ↪ Fin n) ≃ Fin n :=
    { toFun := fun f ↦ f 0
      invFun := fun i ↦ ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
      left_inv := fun f ↦ by
        ext j
        rw [Fin.eq_zero j]
        rfl
      right_inv := fun _ ↦ rfl }
  rw [shufElemSymm_def, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  refine (Finset.sum_congr rfl fun f _ ↦ ?_).trans (e.sum_comp (fun i ↦ X i))
  simp [e, List.ofFn_succ]

/-- At degree `2`, `shufElemSymm X 2` equals
$\frac{1}{2}\bigl((\sum_i X_i)^2 - \sum_i X_i^2\bigr)$. -/
theorem shufElemSymm_two (X : Fin n → Matrix ι ι ℝ) :
    shufElemSymm X 2 = (2 : ℝ)⁻¹ • ((∑ i : Fin n, X i) ^ 2 - ∑ i : Fin n, X i ^ 2) := by
  let e : (Fin 2 ↪ Fin n) ≃ {p : Fin n × Fin n // p.1 ≠ p.2} :=
    { toFun := fun f ↦ ⟨(f 0, f 1), f.injective.ne (by decide)⟩
      invFun := fun p ↦
        ⟨fun j ↦ if j = 0 then p.1.1 else p.1.2, fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;> simp_all [p.2, p.2.symm]⟩
      left_inv := fun f ↦ by
        ext j
        fin_cases j <;> rfl
      right_inv := fun p ↦ by
        ext <;> rfl }
  have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  rw [shufElemSymm_def, hfac]
  congr 1
  have hsum_emb :
      ∑ f : Fin 2 ↪ Fin n, (List.ofFn fun j : Fin 2 ↦ X (f j)).prod =
        ∑ p : {p : Fin n × Fin n // p.1 ≠ p.2}, X p.1.1 * X p.1.2 := by
    refine (Finset.sum_congr rfl fun f _ ↦ ?_).trans
      (e.sum_comp (fun p : {p : Fin n × Fin n // p.1 ≠ p.2} ↦ X p.1.1 * X p.1.2))
    simp [e, List.ofFn_succ]
  have hsub_sum :
      ∑ p : {p : Fin n × Fin n // p.1 ≠ p.2}, X p.1.1 * X p.1.2 =
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≠ p.2),
          X p.1 * X p.2 :=
    (Finset.sum_subtype ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≠ p.2))
      (fun _ ↦ by simp) (fun p ↦ X p.1 * X p.2)).symm
  rw [hsum_emb, hsub_sum]
  have hsq : (∑ i : Fin n, X i) ^ 2 = ∑ p : Fin n × Fin n, X p.1 * X p.2 := by
    rw [sq, Finset.sum_mul_sum]
    exact (Fintype.sum_prod_type' fun i j ↦ X i * X j).symm
  have hdiag :
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 = p.2), X p.1 * X p.2 =
        ∑ i : Fin n, X i ^ 2 := by
    have himg :
        (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 = p.2) =
          Finset.univ.image (fun i : Fin n ↦ (i, i)) := by
      ext ⟨a, b⟩
      simp [eq_comm]
    rw [himg, Finset.sum_image (fun a _ b _ hab ↦ (Prod.mk.inj hab).1)]
    exact Finset.sum_congr rfl fun i _ ↦ (sq (X i)).symm
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin n × Fin n)) (fun p : Fin n × Fin n ↦ p.1 = p.2)
    (fun p ↦ X p.1 * X p.2)
  rw [hsq, ← hsplit, hdiag, add_sub_cancel_left]

private lemma list_ofFn_orderEmbOfFin_congr {α : Type*} {m a b : ℕ} (s : Finset (Fin m))
    (ha : s.card = a) (hb : s.card = b) (M : Fin m → α) :
    (List.ofFn fun j : Fin a ↦ M (s.orderEmbOfFin ha j)) =
      (List.ofFn fun j : Fin b ↦ M (s.orderEmbOfFin hb j)) := by
  subst ha
  subst hb
  rfl

private lemma list_ofFn_one_add_prod :
    ∀ {m : ℕ} (M : Fin m → Matrix ι ι ℝ),
      (List.ofFn fun j : Fin m ↦ 1 + M j).prod =
        ∑ s : Finset (Fin m),
          (List.ofFn fun j : Fin s.card ↦ M (s.orderEmbOfFin rfl j)).prod
  | 0, _ => by
    rw [Fintype.sum_subsingleton _ ∅]
    simp
  | m + 1, M => by
    rw [List.ofFn_succ, List.prod_cons, add_mul, one_mul,
      list_ofFn_one_add_prod (fun j : Fin m ↦ M j.succ), Finset.mul_sum]
    let succEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
    let e : Finset (Fin m) ⊕ Finset (Fin m) ≃ Finset (Fin (m + 1)) :=
      { toFun := Sum.elim
          (fun t ↦ t.map succEmb)
          (fun t ↦ insert 0 (t.map succEmb))
        invFun := fun s ↦
          if 0 ∈ s then
            Sum.inr (s.preimage Fin.succ (Fin.succ_injective m).injOn)
          else
            Sum.inl (s.preimage Fin.succ (Fin.succ_injective m).injOn)
        left_inv := fun x ↦ by
          rcases x with t | t
          · have h0 : (0 : Fin (m + 1)) ∉ t.map succEmb := by
              simp [succEmb]
            simp only [Sum.elim_inl, h0, ↓reduceIte, Sum.inl.injEq]
            ext j
            simp [succEmb]
          · have h0 : (0 : Fin (m + 1)) ∈ insert 0 (t.map succEmb) := by
              simp
            simp only [Sum.elim_inr, h0, ↓reduceIte, Sum.inr.injEq]
            ext j
            simp [succEmb]
        right_inv := fun s ↦ by
          by_cases h0 : (0 : Fin (m + 1)) ∈ s
          · simp only [h0, ↓reduceIte, Sum.elim_inr]
            ext y
            refine Fin.cases ?_ ?_ y
            · simp [h0]
            · intro j
              simp [succEmb]
          · simp only [h0, ↓reduceIte, Sum.elim_inl]
            ext y
            refine Fin.cases ?_ ?_ y
            · simp [h0, succEmb]
            · intro j
              simp [succEmb] }
    rw [← e.sum_comp, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      let s₀ : Finset (Fin (m + 1)) := t.map succEmb
      have hs₀ : s₀.card = t.card := Finset.card_map _
      have hord : ⇑(s₀.orderEmbOfFin hs₀) = fun j : Fin t.card ↦ (t.orderEmbOfFin rfl j).succ := by
        symm
        refine Finset.orderEmbOfFin_unique hs₀ (fun j ↦ ?_) ?_
        · simp [s₀, succEmb]
        · exact (Fin.strictMono_succ).comp (t.orderEmbOfFin rfl).strictMono
      change _ = (List.ofFn fun j : Fin s₀.card ↦ M (s₀.orderEmbOfFin rfl j)).prod
      rw [list_ofFn_orderEmbOfFin_congr s₀ rfl hs₀ M, hord]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      let s₁ : Finset (Fin (m + 1)) := insert 0 (t.map succEmb)
      have h0 : (0 : Fin (m + 1)) ∉ t.map succEmb := by
        simp [succEmb]
      have hs₁ : s₁.card = t.card + 1 := by
        rw [Finset.card_insert_of_notMem h0, Finset.card_map]
      have hord : ⇑(s₁.orderEmbOfFin hs₁) =
          Fin.cons 0 (fun j : Fin t.card ↦ (t.orderEmbOfFin rfl j).succ) := by
        symm
        refine Finset.orderEmbOfFin_unique hs₁ (fun j ↦ ?_) ?_
        · refine Fin.cases ?_ ?_ j
          · simp [s₁]
          · intro i
            simp [s₁, succEmb]
        · intro a b hab
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
          · exact False.elim (lt_irrefl _ hab)
          · simp [Fin.pos_iff_ne_zero]
          · exact False.elim (Nat.not_lt_zero _ hab)
          · simp only [Fin.cons_succ, Fin.succ_lt_succ_iff] at hab ⊢
            exact (t.orderEmbOfFin rfl).strictMono hab
      change _ = (List.ofFn fun j : Fin s₁.card ↦ M (s₁.orderEmbOfFin rfl j)).prod
      rw [list_ofFn_orderEmbOfFin_congr s₁ rfl hs₁ M, hord, List.ofFn_succ, List.prod_cons]
      rfl

private lemma card_perm_extending_embedding {k : ℕ} (hk : k ≤ n)
    (e f : Fin k ↪ Fin n) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ e.trans σ.toEmbedding = f)).card =
      (n - k).factorial := by
  have hfiber_eq : ∀ g : Fin k ↪ Fin n,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ e.trans σ.toEmbedding = g)).card =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ e.trans σ.toEmbedding = e)).card := by
    intro g
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair e g e.injective g.injective
    refine Finset.card_bij (fun σ _ ↦ τ⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      ext j
      have hσj : σ (e j) = g j := DFunLike.congr_fun hσ j
      simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
      rw [hσj, ← hτ j]
      simp
    · intro σ₁ _ σ₂ _ hmul
      exact mul_left_cancel hmul
    · intro π hπ
      refine ⟨τ * π, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      ext j
      have hπj : π (e j) = e j := DFunLike.congr_fun hπ j
      simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
      rw [hπj, hτ j]
  rw [hfiber_eq f]
  set c := (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ e.trans σ.toEmbedding = e)).card
  have hpart :
      ∑ g : Fin k ↪ Fin n,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ e.trans σ.toEmbedding = g)).card =
        Fintype.card (Equiv.Perm (Fin n)) := by
    simpa only [Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise
        (f := fun σ : Equiv.Perm (Fin n) ↦ e.trans σ.toEmbedding)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
  have hsum_const :
      ∑ g : Fin k ↪ Fin n,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ e.trans σ.toEmbedding = g)).card =
        n.descFactorial k * c := by
    calc
      ∑ g : Fin k ↪ Fin n,
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ e.trans σ.toEmbedding = g)).card
        = ∑ _g : Fin k ↪ Fin n, c := Finset.sum_congr rfl fun g _ ↦ hfiber_eq g
      _ = Fintype.card (Fin k ↪ Fin n) * c := by simp
      _ = n.descFactorial k * c := by simp [Fintype.card_embedding_eq]
  have heq : n.descFactorial k * c = n.descFactorial k * (n - k).factorial := by
    rw [hsum_const, Fintype.card_perm, Fintype.card_fin] at hpart
    rw [hpart, mul_comm (n.descFactorial k), Nat.factorial_mul_descFactorial hk]
  exact Nat.eq_of_mul_eq_mul_left (Nat.descFactorial_pos.mpr hk) heq

/-- Expanding the single-epoch shuffled average of `1 + X i` decomposes it into normalized
elementary symmetric matrix words:
$\frac{1}{n!} \sum_{\sigma \in \mathfrak{S}_n} \prod_{j=0}^{n-1} (I + X_{\sigma(j)})
  = I + \sum_{k=1}^n E_k(X)$. -/
theorem shufAvg_one_add (X : Fin n → Matrix ι ι ℝ) :
    shufAvg (fun i ↦ 1 + X i) = 1 + ∑ k ∈ Finset.Icc 1 n, shufElemSymm X k := by
  rw [shufAvg_def]
  have hexp :
      ∑ σ : Equiv.Perm (Fin n), permProd (fun i ↦ 1 + X i) σ =
        ∑ s : Finset (Fin n), ∑ σ : Equiv.Perm (Fin n),
          (List.ofFn fun j : Fin s.card ↦ X (σ (s.orderEmbOfFin rfl j))).prod := by
    calc
      ∑ σ : Equiv.Perm (Fin n), permProd (fun i ↦ 1 + X i) σ
        = ∑ σ : Equiv.Perm (Fin n), ∑ s : Finset (Fin n),
            (List.ofFn fun j : Fin s.card ↦ X (σ (s.orderEmbOfFin rfl j))).prod := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [permProd_def]
          exact list_ofFn_one_add_prod (fun j : Fin n ↦ X (σ j))
      _ = _ := Finset.sum_comm
  rw [hexp]
  have hgroup :
      ∑ s : Finset (Fin n), ∑ σ : Equiv.Perm (Fin n),
        (List.ofFn fun j : Fin s.card ↦ X (σ (s.orderEmbOfFin rfl j))).prod =
        ∑ k ∈ Finset.range (n + 1),
          ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = k),
            ∑ σ : Equiv.Perm (Fin n),
              (List.ofFn fun j : Fin s.card ↦ X (σ (s.orderEmbOfFin rfl j))).prod := by
    refine (Finset.sum_fiberwise_of_maps_to (fun s _ ↦ ?_) _).symm
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact s.card_le_univ.trans_eq (Fintype.card_fin n)
  rw [hgroup, Finset.smul_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (n.factorial : ℝ)⁻¹ •
        ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = k),
          ∑ σ : Equiv.Perm (Fin n),
            (List.ofFn fun j : Fin s.card ↦ X (σ (s.orderEmbOfFin rfl j))).prod =
        shufElemSymm X k := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hs_eval : ∀ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = k),
        ∑ σ : Equiv.Perm (Fin n),
          (List.ofFn fun j : Fin s.card ↦ X (σ (s.orderEmbOfFin rfl j))).prod =
          ((n - k).factorial : ℝ) •
            ∑ f : Fin k ↪ Fin n, (List.ofFn fun j : Fin k ↦ X (f j)).prod := by
      intro s hs
      have hscard : s.card = k := (Finset.mem_filter.mp hs).2
      let e : Fin k ↪ Fin n := (s.orderEmbOfFin hscard).toEmbedding
      have hcongr : ∀ σ : Equiv.Perm (Fin n),
          (List.ofFn fun j : Fin s.card ↦ X (σ (s.orderEmbOfFin rfl j))).prod =
            (List.ofFn fun j : Fin k ↦ X ((e.trans σ.toEmbedding) j)).prod := fun σ ↦ by
        rw [list_ofFn_orderEmbOfFin_congr s rfl hscard (fun i ↦ X (σ i))]
        rfl
      simp_rw [hcongr]
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun σ : Equiv.Perm (Fin n) ↦ e.trans σ.toEmbedding)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      have hconst :
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ e.trans σ.toEmbedding = f),
            (List.ofFn fun j : Fin k ↦ X ((e.trans σ.toEmbedding) j)).prod =
            ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ e.trans σ.toEmbedding = f),
              (List.ofFn fun j : Fin k ↦ X (f j)).prod := by
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        rw [(Finset.mem_filter.mp hσ).2]
      rw [hconst, Finset.sum_const, card_perm_extending_embedding hkn e f,
        Nat.cast_smul_eq_nsmul]
    rw [Finset.sum_congr rfl hs_eval, Finset.sum_const]
    have hpowerset :
        (Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = k)).card = n.choose k := by
      have heq : Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = k) =
          (Finset.univ : Finset (Fin n)).powersetCard k := by
        ext s
        simp [Finset.mem_powersetCard]
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hscalar :
        (n.factorial : ℝ)⁻¹ * ((n.choose k : ℝ) * ((n - k).factorial : ℝ)) =
          (k.factorial : ℝ)⁻¹ := by
      have hfac_id : (n.choose k : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) =
          (n.factorial : ℝ) := by
        exact_mod_cast (by
          rw [mul_right_comm, Nat.choose_mul_factorial_mul_factorial hkn] :
            n.choose k * (n - k).factorial * k.factorial = n.factorial)
      have hnfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      refine mul_right_cancel₀ hkfac ?_
      rw [mul_assoc, hfac_id, inv_mul_cancel₀ hnfac, inv_mul_cancel₀ hkfac]
    rw [hpowerset, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, mul_assoc, hscalar,
      shufElemSymm_def]
  rw [Finset.sum_congr rfl hterm]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp), shufElemSymm_zero]

/-- For `2 ≤ n`, isolating the degree-`1` and degree-`2` terms `T = -∑ i, X i` and
`Q = ∑ i, X i ^ 2` in `1 - shufAvg (fun i ↦ 1 + X i)` gives
$I - \widetilde{R} = T + \frac{1}{2}(Q - T^2) - \sum_{k=3}^n E_k(X)$. -/
theorem one_sub_shufAvg_one_add (hn : 2 ≤ n) (X : Fin n → Matrix ι ι ℝ) :
    1 - shufAvg (fun i ↦ 1 + X i) =
      (- ∑ i, X i) + (2 : ℝ)⁻¹ • ((∑ i, X i ^ 2) - (- ∑ i, X i) ^ 2) -
        ∑ k ∈ Finset.Icc 3 n, shufElemSymm X k := by
  have hIcc : Finset.Icc 1 n = insert 1 (insert 2 (Finset.Icc 3 n)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [shufAvg_one_add, hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    shufElemSymm_one, shufElemSymm_two, neg_sq, ← sub_sub (1 : Matrix ι ι ℝ), sub_self, zero_sub,
    neg_add_rev, neg_add_rev, ← smul_neg, neg_sub]
  abel

end ShufElemSymm

/-! ### Operator and Quadratic-Form Bounds for Near-Identity Shuffled Products -/

section SingleMatrixBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `M` is a real symmetric matrix with Euclidean operator norm `‖M‖ < 1`, then `1 + M` is
positive definite. -/
theorem IsSymm.posDef_one_add_of_l2_opNorm_lt_one {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hnorm : ‖M‖ < 1) : (1 + M).PosDef := by
  have hlo : -(‖M‖ • (1 : Matrix ι ι ℝ)) ≤ M :=
    (IsSymm.loewner_bounds_of_l2_opNorm_le hM (le_refl ‖M‖)).1
  have hpsd : (M + ‖M‖ • (1 : Matrix ι ι ℝ)).PosSemidef := by
    simpa [sub_neg_eq_add] using Matrix.le_iff.mp hlo
  have hpd : ((1 - ‖M‖) • (1 : Matrix ι ι ℝ)).PosDef :=
    PosDef.one.smul (sub_pos.mpr hnorm)
  have hdecomp : (1 : Matrix ι ι ℝ) + M =
      (1 - ‖M‖) • (1 : Matrix ι ι ℝ) + (M + ‖M‖ • (1 : Matrix ι ι ℝ)) := by
    rw [sub_smul, one_smul]
    abel
  rw [hdecomp]
  exact hpd.add_posSemidef hpsd

/-- If `M` is a real symmetric matrix with Euclidean operator norm `‖M‖ < 1`, then `0 ≤ 1 + M` in
the Loewner order. -/
theorem IsSymm.one_add_nonneg_of_l2_opNorm_lt_one {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hnorm : ‖M‖ < 1) : (0 : Matrix ι ι ℝ) ≤ 1 + M :=
  (IsSymm.posDef_one_add_of_l2_opNorm_lt_one hM hnorm).posSemidef.nonneg

/-- For a positive-semidefinite matrix `0 ≤ T` satisfying `T ≤ c • 1`, one has `T ^ 2 ≤ c • T` in
the Loewner order. -/
theorem sq_le_smul_of_nonneg_of_le_smul_one {T : Matrix ι ι ℝ} {c : ℝ}
    (hT : 0 ≤ T) (hhi : T ≤ c • 1) : T ^ 2 ≤ c • T := by
  have hTs : IsSelfAdjoint T := IsSelfAdjoint.of_nonneg hT
  have hhi' : T ≤ algebraMap ℝ (Matrix ι ι ℝ) c := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hhi
  have hspec_le : ∀ x ∈ spectrum ℝ T, x ≤ c :=
    (le_algebraMap_iff_spectrum_le hTs).mp hhi'
  rw [← cfc_pow_id (R := ℝ) T 2 hTs, ← cfc_const_mul_id (R := ℝ) c T hTs]
  refine cfc_mono fun x hx ↦ ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hT hx
  simpa only [sq] using mul_le_mul_of_nonneg_right (hspec_le x hx) hx0

/-- Every positive-semidefinite matrix `0 ≤ T` satisfies the operator inequality
`T ^ 2 ≤ ‖T‖ • T`. -/
theorem sq_le_l2_opNorm_smul_of_nonneg {T : Matrix ι ι ℝ} (hT : 0 ≤ T) :
    T ^ 2 ≤ ‖T‖ • T := by
  have hTsymm : T.IsSymm := by
    have hH : T.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hT).isHermitian
    simpa only [IsSymm, ← conjTranspose_eq_transpose_of_trivial] using hH.eq
  exact sq_le_smul_of_nonneg_of_le_smul_one hT
    (IsSymm.loewner_bounds_of_l2_opNorm_le hTsymm (le_refl ‖T‖)).2

private lemma list_prod_norm_le {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ (l : List (Matrix ι ι ℝ)), (∀ M ∈ l, ‖M‖ ≤ δ) → ‖l.prod‖ ≤ δ ^ l.length
  | [], _ => by
    simp only [List.prod_nil, List.length_nil, pow_zero, cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  | M :: tail, hmem => by
    simp only [List.prod_cons, List.length_cons, pow_succ']
    refine (norm_mul_le M tail.prod).trans ?_
    exact mul_le_mul (hmem M List.mem_cons_self)
      (list_prod_norm_le hδ tail fun N hN ↦ hmem N (List.mem_cons_of_mem M hN))
      (norm_nonneg _) hδ

private lemma list_ofFn_prod_split_ends {k : ℕ} (hk : 2 ≤ k) (g : Fin k → Matrix ι ι ℝ) :
    (List.ofFn g).prod =
      g ⟨0, by omega⟩ *
        (List.ofFn fun j : Fin (k - 2) ↦ g ⟨j.1 + 1, by omega⟩).prod *
        g ⟨k - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h1 : List.ofFn g = g ⟨0, by omega⟩ :: List.ofFn (fun j : Fin (m + 1) ↦ g j.succ) := by
    rw [List.ofFn_succ]
    rfl
  have h2 : List.ofFn (fun j : Fin (m + 1) ↦ g j.succ) =
      (List.ofFn fun j : Fin m ↦ g (Fin.castSucc j).succ).concat (g (Fin.last m).succ) := by
    rw [List.ofFn_succ', List.concat_eq_append]
  rw [h1, h2, List.prod_cons, List.concat_eq_append, List.prod_append, List.prod_singleton,
    Matrix.mul_assoc]
  rfl

end SingleMatrixBounds

section WordQuadraticBounds

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For positive-semidefinite `T` with `‖T‖ ≤ n * δ` and `n * δ ≤ 2`, every vector `v : ι → ℝ`
satisfies $0 \le \bigl(1 - \frac{n\delta}{2}\bigr) v^\top T v
  \le v^\top \bigl(T - \frac{1}{2} T^2\bigr) v$. -/
theorem dotProduct_sub_half_sq_mulVec_ge {T : Matrix ι ι ℝ} {δ : ℝ}
    (hT : 0 ≤ T) (hnorm : ‖T‖ ≤ (n : ℝ) * δ) (hδ : (n : ℝ) * δ ≤ 2) (v : ι → ℝ) :
    0 ≤ (1 - (n : ℝ) * δ / 2) * (star v ⬝ᵥ (T *ᵥ v)) ∧
      (1 - (n : ℝ) * δ / 2) * (star v ⬝ᵥ (T *ᵥ v)) ≤
        star v ⬝ᵥ ((T - (2 : ℝ)⁻¹ • T ^ 2) *ᵥ v) := by
  have ht_nonneg : 0 ≤ star v ⬝ᵥ (T *ᵥ v) :=
    (Matrix.nonneg_iff_posSemidef.mp hT).dotProduct_mulVec_nonneg v
  refine ⟨mul_nonneg (by linarith) ht_nonneg, ?_⟩
  have hsq_le : T ^ 2 ≤ ((n : ℝ) * δ) • T :=
    (sq_le_l2_opNorm_smul_of_nonneg hT).trans <| by
      rw [Matrix.le_iff, ← sub_smul]
      exact (Matrix.nonneg_iff_posSemidef.mp hT).smul (sub_nonneg.mpr hnorm)
  have hquad_sq :
      star v ⬝ᵥ (T ^ 2 *ᵥ v) ≤ ((n : ℝ) * δ) * (star v ⬝ᵥ (T *ᵥ v)) := by
    have hdiff := (Matrix.le_iff.mp hsq_le).dotProduct_mulVec_nonneg v
    simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      sub_nonneg] at hdiff
    exact hdiff
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linarith

/-- Cauchy--Schwarz bound on a degree-`k` matrix word (`2 ≤ k`) of symmetric matrices `X i` bounded
in spectral norm by `δ`:
$|v^\top X_{f(0)} \cdots X_{f(k-1)} v| \le \|X_{f(0)} v\| \, \delta^{k-2} \, \|X_{f(k-1)} v\|$. -/
theorem abs_dotProduct_word_mulVec_le {k : ℕ} (hk : 2 ≤ k)
    {X : Fin n → Matrix ι ι ℝ} (hX : ∀ i, (X i).IsSymm)
    {δ : ℝ} (hδ : 0 ≤ δ) (hnorm : ∀ i, ‖X i‖ ≤ δ)
    (f : Fin k ↪ Fin n) (v : ι → ℝ) :
    |star v ⬝ᵥ ((List.ofFn fun j : Fin k ↦ X (f j)).prod *ᵥ v)| ≤
      ‖toEuclideanCLM (𝕜 := ℝ) (X (f ⟨0, by omega⟩)) (WithLp.toLp 2 v)‖ * δ ^ (k - 2) *
        ‖toEuclideanCLM (𝕜 := ℝ) (X (f ⟨k - 1, by omega⟩)) (WithLp.toLp 2 v)‖ := by
  set i₀ : Fin n := f ⟨0, by omega⟩
  set i₁ : Fin n := f ⟨k - 1, by omega⟩
  set M : Matrix ι ι ℝ := (List.ofFn fun j : Fin (k - 2) ↦ X (f ⟨j.1 + 1, by omega⟩)).prod
  rw [list_ofFn_prod_split_ends hk (fun j ↦ X (f j))]
  change |star v ⬝ᵥ ((X i₀ * M * X i₁) *ᵥ v)| ≤ _
  have hM_norm : ‖M‖ ≤ δ ^ (k - 2) := by
    simpa only [M, List.length_ofFn] using
      list_prod_norm_le hδ (List.ofFn fun j : Fin (k - 2) ↦ X (f ⟨j.1 + 1, by omega⟩))
        (by
          intro N hN
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hN
          exact hnorm _)
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hdot :
      star v ⬝ᵥ ((X i₀ * M * X i₁) *ᵥ v) =
        inner ℝ (toEuclideanCLM (𝕜 := ℝ) (X i₀) u)
          (toEuclideanCLM (𝕜 := ℝ) M (toEuclideanCLM (𝕜 := ℝ) (X i₁) u)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM, ofLp_toEuclideanCLM,
      ofLp_toEuclideanCLM]
    simp only [u, star_trivial, Matrix.mul_assoc, ← mulVec_mulVec]
    rw [dotProduct_mulVec, ← mulVec_transpose, (hX i₀).eq, dotProduct_comm]
  rw [hdot]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc
    ‖toEuclideanCLM (𝕜 := ℝ) M (toEuclideanCLM (𝕜 := ℝ) (X i₁) u)‖
      ≤ ‖toEuclideanCLM (𝕜 := ℝ) M‖ * ‖toEuclideanCLM (𝕜 := ℝ) (X i₁) u‖ :=
        (toEuclideanCLM (𝕜 := ℝ) M).le_opNorm _
    _ = ‖M‖ * ‖toEuclideanCLM (𝕜 := ℝ) (X i₁) u‖ := by rw [l2_opNorm_toEuclideanCLM]
    _ ≤ δ ^ (k - 2) * ‖toEuclideanCLM (𝕜 := ℝ) (X i₁) u‖ :=
        mul_le_mul_of_nonneg_right hM_norm (norm_nonneg _)

private lemma sum_embedding_apply {n k : ℕ} (j₀ : Fin k) (g : Fin n → ℝ) :
    ∑ f : Fin k ↪ Fin n, g (f j₀) =
      ((n - 1).descFactorial (k - 1) : ℝ) * ∑ i : Fin n, g i := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin k ↪ Fin n ↦ f j₀)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst :
      ∑ f ∈ Finset.univ.filter (fun f : Fin k ↪ Fin n ↦ f j₀ = i), g (f j₀) =
        ∑ _f ∈ Finset.univ.filter (fun f : Fin k ↪ Fin n ↦ f j₀ = i), g i :=
    Finset.sum_congr rfl fun f hf ↦ congrArg g (Finset.mem_filter.mp hf).2
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard :
      (Finset.univ.filter (fun f : Fin k ↪ Fin n ↦ f j₀ = i)).card =
        Fintype.card ({j : Fin k // j ≠ j₀} ↪ {x : Fin n // x ≠ i}) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨f, hf⟩ ↦
          ⟨fun j ↦ ⟨f j.1, fun hfj ↦
              j.2 <| f.injective <| hfj.trans (Finset.mem_filter.mp hf).2.symm⟩,
            fun a b hab ↦ Subtype.ext <| f.injective <| congrArg Subtype.val hab⟩
        invFun := fun e ↦
          ⟨⟨fun j ↦ if h : j = j₀ then i else (e ⟨j, h⟩).1, fun a b hab ↦ by
              dsimp only at hab
              split_ifs at hab with ha hb
              · exact ha.trans hb.symm
              · exact False.elim ((e ⟨b, hb⟩).2 hab.symm)
              · exact False.elim ((e ⟨a, ha⟩).2 hab)
              · exact congrArg Subtype.val (e.injective (Subtype.ext hab))⟩,
            by simp⟩
        left_inv := fun ⟨f, hf⟩ ↦ by
          ext j
          simp only [Function.Embedding.coeFn_mk]
          split_ifs with hj
          · rw [hj, (Finset.mem_filter.mp hf).2]
          · rfl
        right_inv := fun e ↦ by
          ext j
          simp [j.2] }
  have hk_card : Fintype.card {j : Fin k // j ≠ j₀} = k - 1 := by
    simp [Fintype.card_subtype_compl]
  have hn_card : Fintype.card {x : Fin n // x ≠ i} = n - 1 := by
    simp [Fintype.card_subtype_compl]
  rw [hcard, Fintype.card_embedding_eq, hk_card, hn_card]

/-- Quadratic-form bound on the degree-`k` shuffled elementary symmetric matrix `shufElemSymm X k`
for `3 ≤ k`:
$|v^\top E_k(X) v| \le \frac{(n-1)_{k-1}}{k!} \delta^{k-2} \sum_i \|X_i v\|^2$. -/
theorem abs_dotProduct_shufElemSymm_mulVec_le {k : ℕ} (hk : 3 ≤ k)
    {X : Fin n → Matrix ι ι ℝ} (hX : ∀ i, (X i).IsSymm)
    {δ : ℝ} (hδ : 0 ≤ δ) (hnorm : ∀ i, ‖X i‖ ≤ δ) (v : ι → ℝ) :
    |star v ⬝ᵥ (shufElemSymm X k *ᵥ v)| ≤
      ((Nat.descFactorial (n - 1) (k - 1) : ℝ) / k.factorial) * δ ^ (k - 2) *
        (∑ i, ‖toEuclideanCLM (𝕜 := ℝ) (X i) (WithLp.toLp 2 v)‖ ^ 2) := by
  have hk2 : 2 ≤ k := by omega
  let q : Fin n → ℝ := fun i ↦ ‖toEuclideanCLM (𝕜 := ℝ) (X i) (WithLp.toLp 2 v)‖
  have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [shufElemSymm_def, smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hfac_pos), sum_mulVec, dotProduct_sum]
  have hsum_abs :
      |∑ f : Fin k ↪ Fin n, star v ⬝ᵥ ((List.ofFn fun j : Fin k ↦ X (f j)).prod *ᵥ v)| ≤
        ∑ f : Fin k ↪ Fin n,
          (δ ^ (k - 2) / 2) * (q (f ⟨0, by omega⟩) ^ 2 + q (f ⟨k - 1, by omega⟩) ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun f _ ↦ ?_
    refine (abs_dotProduct_word_mulVec_le hk2 hX hδ hnorm f v).trans ?_
    have hamgm : q (f ⟨0, by omega⟩) * q (f ⟨k - 1, by omega⟩) ≤
        (q (f ⟨0, by omega⟩) ^ 2 + q (f ⟨k - 1, by omega⟩) ^ 2) / 2 := by
      linarith [sq_nonneg (q (f ⟨0, by omega⟩) - q (f ⟨k - 1, by omega⟩))]
    calc
      q (f ⟨0, by omega⟩) * δ ^ (k - 2) * q (f ⟨k - 1, by omega⟩)
        = δ ^ (k - 2) * (q (f ⟨0, by omega⟩) * q (f ⟨k - 1, by omega⟩)) := by ring
      _ ≤ δ ^ (k - 2) * ((q (f ⟨0, by omega⟩) ^ 2 + q (f ⟨k - 1, by omega⟩) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hamgm (pow_nonneg hδ _)
      _ = (δ ^ (k - 2) / 2) * (q (f ⟨0, by omega⟩) ^ 2 + q (f ⟨k - 1, by omega⟩) ^ 2) := by ring
  refine (mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr hfac_pos.le)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    sum_embedding_apply ⟨0, by omega⟩ (fun i ↦ q i ^ 2),
    sum_embedding_apply ⟨k - 1, by omega⟩ (fun i ↦ q i ^ 2)]
  dsimp [q]
  ring_nf
  rfl

/-- Summing `abs_dotProduct_shufElemSymm_mulVec_le` over `3 ≤ k ≤ n` yields
$\sum_{k=3}^n |v^\top E_k(X) v| \le \bigl(\sum_i \|X_i v\|^2\bigr)
  \sum_{k=3}^n \frac{(n-1)_{k-1}}{k!} \delta^{k-2}$. -/
theorem sum_abs_dotProduct_shufElemSymm_mulVec_le
    {X : Fin n → Matrix ι ι ℝ} (hX : ∀ i, (X i).IsSymm)
    {δ : ℝ} (hδ : 0 ≤ δ) (hnorm : ∀ i, ‖X i‖ ≤ δ) (v : ι → ℝ) :
    ∑ k ∈ Finset.Icc 3 n, |star v ⬝ᵥ (shufElemSymm X k *ᵥ v)| ≤
      (∑ i, ‖toEuclideanCLM (𝕜 := ℝ) (X i) (WithLp.toLp 2 v)‖ ^ 2) *
        ∑ k ∈ Finset.Icc 3 n,
          ((Nat.descFactorial (n - 1) (k - 1) : ℝ) / k.factorial) * δ ^ (k - 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
  simpa only [mul_comm] using abs_dotProduct_shufElemSymm_mulVec_le hk3 hX hδ hnorm v

end WordQuadraticBounds

/-- Sharp finite-sum tail inequality: for `2 ≤ n` and `0 ≤ δ ≤ 1 / (4 * n ^ 2)`,
$\sum_{k=3}^n \frac{(n-1)_{k-1}}{k!} \delta^{k-2} < \frac{1}{24}$. -/
theorem sum_descFactorial_div_factorial_mul_pow_lt_one_div_twenty_four {n : ℕ} {δ : ℝ}
    (hn : 2 ≤ n) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / (4 * (n : ℝ) ^ 2)) :
    ∑ k ∈ Finset.Icc 3 n,
      ((Nat.descFactorial (n - 1) (k - 1) : ℝ) / k.factorial) * δ ^ (k - 2) < 1 / 24 := by
  by_cases hn2 : n = 2
  · subst hn2
    norm_num
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let f : ℕ → ℝ := fun k ↦
    ((Nat.descFactorial (n - 1) (k - 1) : ℝ) / k.factorial) * δ ^ (k - 2)
  have hf_nonneg : ∀ k, 0 ≤ f k := fun k ↦
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hδ₀ _)
  have hsub : Finset.Icc 3 n ⊆ insert 3 (insert 4 (Finset.Icc 5 n)) := by
    intro k hk
    simp only [Finset.mem_Icc, Finset.mem_insert] at hk ⊢
    omega
  have hsplit : ∑ k ∈ Finset.Icc 3 n, f k ≤ f 3 + f 4 + ∑ k ∈ Finset.Icc 5 n, f k := by
    calc
      ∑ k ∈ Finset.Icc 3 n, f k
        ≤ ∑ k ∈ insert 3 (insert 4 (Finset.Icc 5 n)), f k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hf_nonneg k
      _ = f 3 + f 4 + ∑ k ∈ Finset.Icc 5 n, f k := by
          rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc]
  have hf3 : f 3 ≤ 1 / 24 - 1 / (12 * (n : ℝ)) := by
    have hdesc3 : (Nat.descFactorial (n - 1) 2 : ℝ) ≤ (n : ℝ) ^ 2 - 2 * (n : ℝ) := by
      have hnat : Nat.descFactorial (n - 1) 2 = (n - 1) * (n - 2) := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.sub_sub, mul_comm]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        simpa using Nat.cast_sub (by omega : 1 ≤ n)
      have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        simpa using Nat.cast_sub (by omega : 2 ≤ n)
      rw [hnat, Nat.cast_mul, hcast, hcast2]
      have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      nlinarith
    have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    change ((Nat.descFactorial (n - 1) 2 : ℝ) / Nat.factorial 3) * δ ^ 1 ≤ _
    rw [hfac3, pow_one]
    calc
      ((Nat.descFactorial (n - 1) 2 : ℝ) / 6) * δ
        ≤ (((n : ℝ) ^ 2 - 2 * (n : ℝ)) / 6) * (1 / (4 * (n : ℝ) ^ 2)) := by
          refine mul_le_mul (div_le_div_of_nonneg_right hdesc3 (by norm_num)) hδ hδ₀ ?_
          have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
          nlinarith
      _ = 1 / 24 - 1 / (12 * (n : ℝ)) := by
          field_simp
          ring
  have hf4 : f 4 ≤ 1 / (384 * (n : ℝ)) := by
    have hdesc4 : (Nat.descFactorial (n - 1) 3 : ℝ) ≤ (n : ℝ) ^ 3 := by
      exact_mod_cast ((n - 1).descFactorial_le_pow 3).trans (Nat.pow_le_pow_left (Nat.sub_le n 1) 3)
    have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
    have hδ2 : δ ^ 2 ≤ (1 / (4 * (n : ℝ) ^ 2)) ^ 2 := pow_le_pow_left₀ hδ₀ hδ 2
    change ((Nat.descFactorial (n - 1) 3 : ℝ) / Nat.factorial 4) * δ ^ 2 ≤ _
    rw [hfac4]
    calc
      ((Nat.descFactorial (n - 1) 3 : ℝ) / 24) * δ ^ 2
        ≤ ((n : ℝ) ^ 3 / 24) * (1 / (4 * (n : ℝ) ^ 2)) ^ 2 := by
          refine mul_le_mul (div_le_div_of_nonneg_right hdesc4 (by norm_num)) hδ2
            (pow_nonneg hδ₀ 2) (by positivity)
      _ = 1 / (384 * (n : ℝ)) := by
          field_simp
          ring
  have hf5 : ∑ k ∈ Finset.Icc 5 n, f k ≤ 1 / (1536 * (n : ℝ)) := by
    have hterm5 : ∀ k ∈ Finset.Icc 5 n, f k ≤ 1 / (1536 * (n : ℝ) ^ 2) := by
      intro k hk
      have hk5 : 5 ≤ k := (Finset.mem_Icc.mp hk).1
      have hdesc : (Nat.descFactorial (n - 1) (k - 1) : ℝ) ≤ (n : ℝ) ^ (k - 1) := by
        exact_mod_cast ((n - 1).descFactorial_le_pow (k - 1)).trans
          (Nat.pow_le_pow_left (Nat.sub_le n 1) (k - 1))
      have hfac : (24 : ℝ) ≤ k.factorial := by
        have h4 : Nat.factorial 4 ≤ k.factorial := Nat.factorial_le (by omega)
        exact_mod_cast h4
      have hnδ_le : (n : ℝ) * δ ≤ 1 / (4 * (n : ℝ)) := by
        calc
          (n : ℝ) * δ ≤ (n : ℝ) * (1 / (4 * (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hδ hn_pos.le
          _ = 1 / (4 * (n : ℝ)) := by
            field_simp
      have hnδ_one : (n : ℝ) * δ ≤ 1 := by
        refine hnδ_le.trans ?_
        have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        have hn1 : (1 : ℝ) ≤ 4 * (n : ℝ) := by linarith
        exact div_le_one_of_le₀ hn1 (by positivity)
      have hpow_le : ((n : ℝ) * δ) ^ (k - 2) ≤ (1 / (4 * (n : ℝ))) ^ 3 := by
        calc
          ((n : ℝ) * δ) ^ (k - 2) ≤ ((n : ℝ) * δ) ^ 3 :=
            pow_le_pow_of_le_one (mul_nonneg hn_pos.le hδ₀) hnδ_one (by omega)
          _ ≤ (1 / (4 * (n : ℝ))) ^ 3 :=
            pow_le_pow_left₀ (mul_nonneg hn_pos.le hδ₀) hnδ_le 3
      have hk_exp : k - 1 = (k - 2) + 1 := by omega
      calc
        f k ≤ ((n : ℝ) ^ (k - 1) / 24) * δ ^ (k - 2) := by
          refine mul_le_mul ?_ (le_refl _) (pow_nonneg hδ₀ _) (by positivity)
          exact (div_le_div_of_nonneg_right hdesc (Nat.cast_nonneg _)).trans
            (div_le_div_of_nonneg_left (pow_nonneg hn_pos.le _) (by norm_num) hfac)
        _ = ((n : ℝ) / 24) * ((n : ℝ) * δ) ^ (k - 2) := by
          rw [hk_exp, pow_succ, mul_pow]
          ring
        _ ≤ ((n : ℝ) / 24) * (1 / (4 * (n : ℝ))) ^ 3 :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = 1 / (1536 * (n : ℝ) ^ 2) := by
          field_simp
          ring
    calc
      ∑ k ∈ Finset.Icc 5 n, f k
        ≤ ∑ _k ∈ Finset.Icc 5 n, (1 / (1536 * (n : ℝ) ^ 2)) := Finset.sum_le_sum hterm5
      _ = ((Finset.Icc 5 n).card : ℝ) * (1 / (1536 * (n : ℝ) ^ 2)) := by simp
      _ ≤ (n : ℝ) * (1 / (1536 * (n : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.Icc 5 n).card ≤ n := by
            rw [Nat.card_Icc]
            omega
          exact_mod_cast hcard
      _ = 1 / (1536 * (n : ℝ)) := by
          field_simp
  have hgap : 0 < 1 / (12 * (n : ℝ)) - 1 / (384 * (n : ℝ)) - 1 / (1536 * (n : ℝ)) := by
    have heq : 1 / (12 * (n : ℝ)) - 1 / (384 * (n : ℝ)) - 1 / (1536 * (n : ℝ)) =
        123 / (1536 * (n : ℝ)) := by
      field_simp
      ring
    rw [heq]
    positivity
  linarith

/-- For `2 ≤ n` and `0 ≤ δ ≤ 1 / (4 * n ^ 2)`, the high-order tail sum satisfies
$\sum_{k=3}^n \frac{(n-1)_{k-1}}{k!} \delta^{k-2} < \frac{1}{4}$. -/
theorem sum_descFactorial_div_factorial_mul_pow_lt_one_div_four {n : ℕ} {δ : ℝ}
    (hn : 2 ≤ n) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / (4 * (n : ℝ) ^ 2)) :
    ∑ k ∈ Finset.Icc 3 n,
      ((Nat.descFactorial (n - 1) (k - 1) : ℝ) / k.factorial) * δ ^ (k - 2) < 1 / 4 :=
  (sum_descFactorial_div_factorial_mul_pow_lt_one_div_twenty_four hn hδ₀ hδ).trans (by norm_num)

section NearIdentityAmGm

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If every `X i` has spectral norm `‖X i‖ ≤ δ` (`0 ≤ δ`), then
$\|E_k(X)\| \le \binom{n}{k} \delta^k$ for every `k : ℕ`. -/
theorem norm_shufElemSymm_le {X : Fin n → Matrix ι ι ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hnorm : ∀ i, ‖X i‖ ≤ δ) (k : ℕ) :
    ‖shufElemSymm X k‖ ≤ (n.choose k : ℝ) * δ ^ k := by
  have hkfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [shufElemSymm_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hkfac_pos.le)]
  have hsum :
      ‖∑ f : Fin k ↪ Fin n, (List.ofFn fun j : Fin k ↦ X (f j)).prod‖ ≤
        (n.descFactorial k : ℝ) * δ ^ k := by
    calc
      ‖∑ f : Fin k ↪ Fin n, (List.ofFn fun j : Fin k ↦ X (f j)).prod‖
        ≤ ∑ f : Fin k ↪ Fin n, ‖(List.ofFn fun j : Fin k ↦ X (f j)).prod‖ := norm_sum_le _ _
      _ ≤ ∑ _f : Fin k ↪ Fin n, δ ^ k := by
          refine Finset.sum_le_sum fun f _ ↦ ?_
          simpa only [List.length_ofFn] using
            list_prod_norm_le hδ (List.ofFn fun j : Fin k ↦ X (f j)) (by
              intro M hM
              obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hM
              exact hnorm _)
      _ = (Fintype.card (Fin k ↪ Fin n) : ℝ) * δ ^ k := by simp
      _ = (n.descFactorial k : ℝ) * δ ^ k := by simp [Fintype.card_embedding_eq]
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hkfac_pos.le)).trans_eq ?_
  have hdesc : (n.descFactorial k : ℝ) = (k.factorial : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k
  rw [hdesc]
  field_simp

/-- If every `X i` has spectral norm `‖X i‖ ≤ δ` (`0 ≤ δ`), then
$\|\widetilde{R} - I\| \le (1 + \delta)^n - 1$. -/
theorem norm_shufAvg_one_add_sub_one_le {X : Fin n → Matrix ι ι ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hnorm : ∀ i, ‖X i‖ ≤ δ) :
    ‖shufAvg (fun i ↦ 1 + X i) - 1‖ ≤ (1 + δ) ^ n - 1 := by
  rw [shufAvg_one_add, add_sub_cancel_left]
  calc
    ‖∑ k ∈ Finset.Icc 1 n, shufElemSymm X k‖
      ≤ ∑ k ∈ Finset.Icc 1 n, ‖shufElemSymm X k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * δ ^ k :=
        Finset.sum_le_sum fun k _ ↦ norm_shufElemSymm_le hδ hnorm k
    _ = (1 + δ) ^ n - 1 := by
        have hbinom := add_pow δ (1 : ℝ) n
        have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [add_comm 1 δ, hbinom, hrange, Finset.sum_insert (by simp)]
        simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
        rw [add_comm 1, add_sub_cancel_right]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring

end NearIdentityAmGm

/-- For `1 ≤ n` and `0 ≤ δ ≤ 1 / (4 * n ^ 2)`, one has
$(1 + \delta)^n - 1 \le e^{1/(4n)} - 1$. -/
theorem one_add_pow_sub_one_le_exp_sub_one {n : ℕ} {δ : ℝ}
    (hn : 1 ≤ n) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / (4 * (n : ℝ) ^ 2)) :
    (1 + δ) ^ n - 1 ≤ Real.exp (1 / (4 * (n : ℝ))) - 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
  have hpow : (1 + δ) ^ n ≤ Real.exp ((n : ℝ) * δ) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (add_nonneg zero_le_one hδ₀) h1 n
  have hmul : (n : ℝ) * δ ≤ 1 / (4 * (n : ℝ)) := by
    calc
      (n : ℝ) * δ ≤ (n : ℝ) * (1 / (4 * (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hδ hn_pos.le
      _ = 1 / (4 * (n : ℝ)) := by
        field_simp
  linarith [Real.exp_le_exp.mpr hmul]

/-- For `1 ≤ n`, $e^{1/(4n)} - 1 < 1$. -/
theorem exp_one_div_four_mul_sub_one_lt_one {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (1 / (4 * (n : ℝ))) - 1 < 1 := by
  set x : ℝ := 1 / (4 * (n : ℝ))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx_le : x ≤ 1 / 4 := by
    dsimp [x]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hexp_neg : 1 - x ≤ Real.exp (-x) := by
    linarith [Real.add_one_le_exp (-x)]
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    calc
      (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_right hexp_neg (Real.exp_pos x).le
      _ = Real.exp (-x + x) := (Real.exp_add (-x) x).symm
      _ = 1 := by simp
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  nlinarith

section ShufAvgOneAddBounds

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `1 ≤ n` and the symmetric matrices `X i` satisfy `‖X i‖ ≤ 1 / (4 * n ^ 2)`, then the
single-epoch shuffled product average $\widetilde{R} = \mathrm{shufAvg}(I + X)$ is strictly
positive definite ($\widetilde{R} \succ 0$). -/
theorem posDef_shufAvg_one_add (hn : 1 ≤ n) {X : Fin n → Matrix ι ι ℝ}
    (hX : ∀ i, (X i).IsSymm)
    (hnorm : ∀ i, ‖X i‖ ≤ 1 / (4 * (n : ℝ) ^ 2)) :
    (shufAvg (fun i ↦ 1 + X i)).PosDef := by
  let δ : ℝ := 1 / (4 * (n : ℝ) ^ 2)
  have hδ₀ : 0 ≤ δ := by positivity
  have hsymm_R : (shufAvg (fun i ↦ 1 + X i)).IsSymm :=
    isSymm_shufAvg fun i ↦ isSymm_one.add (hX i)
  have hsymm_sub : (shufAvg (fun i ↦ 1 + X i) - 1).IsSymm :=
    hsymm_R.sub isSymm_one
  have hnorm_lt : ‖shufAvg (fun i ↦ 1 + X i) - 1‖ < 1 :=
    (norm_shufAvg_one_add_sub_one_le hδ₀ hnorm).trans_lt <|
      (one_add_pow_sub_one_le_exp_sub_one hn hδ₀ (le_refl δ)).trans_lt
        (exp_one_div_four_mul_sub_one_lt_one hn)
  simpa only [add_sub_cancel] using IsSymm.posDef_one_add_of_l2_opNorm_lt_one hsymm_sub hnorm_lt

/-- Near-identity shuffled AM--GM bounds: if `1 ≤ n` and the symmetric matrices `X i` satisfy
`gradAvg (fun i ↦ 1 + X i) ≤ 1` and `‖X i‖ ≤ 1 / (4 * n ^ 2)`, then
`0 ≤ shufAvg (fun i ↦ 1 + X i)` and `shufAvg (fun i ↦ 1 + X i) ≤ 1` in the Loewner order. -/
theorem shufAvg_one_add_bounds (hn : 1 ≤ n) {X : Fin n → Matrix ι ι ℝ}
    (hX : ∀ i, (X i).IsSymm)
    (havg : gradAvg (fun i ↦ 1 + X i) ≤ 1)
    (hnorm : ∀ i, ‖X i‖ ≤ 1 / (4 * (n : ℝ) ^ 2)) :
    0 ≤ shufAvg (fun i ↦ 1 + X i) ∧ shufAvg (fun i ↦ 1 + X i) ≤ 1 := by
  refine ⟨(posDef_shufAvg_one_add hn hX hnorm).posSemidef.nonneg, ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    simpa only [shufAvg_fin_one, gradAvg_fin_one] using havg
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let δ : ℝ := 1 / (4 * (n : ℝ) ^ 2)
  have hδ₀ : 0 ≤ δ := by positivity
  let T : Matrix ι ι ℝ := - ∑ i, X i
  let Q : Matrix ι ι ℝ := ∑ i, X i ^ 2
  have hT_nonneg : 0 ≤ T := by
    have hgrad_eq : gradAvg (fun i ↦ 1 + X i) = 1 - (n : ℝ)⁻¹ • T := by
      rw [gradAvg_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_add,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
      simp [T, sub_eq_add_neg]
    rw [hgrad_eq] at havg
    have hinvT : (0 : Matrix ι ι ℝ) ≤ (n : ℝ)⁻¹ • T := by
      rw [Matrix.nonneg_iff_posSemidef]
      simpa only [sub_sub_cancel] using Matrix.le_iff.mp havg
    have hpsd := (Matrix.nonneg_iff_posSemidef.mp hinvT).smul hn_pos.le
    simpa only [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul] using hpsd.nonneg
  have hT_norm : ‖T‖ ≤ (n : ℝ) * δ := by
    dsimp [T]
    rw [norm_neg]
    calc
      ‖∑ i : Fin n, X i‖ ≤ ∑ i : Fin n, ‖X i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum fun i _ ↦ hnorm i
      _ = (n : ℝ) * δ := by simp
  have hnδ_le : (n : ℝ) * δ ≤ 2 := by
    have heq : (n : ℝ) * δ = 1 / (4 * (n : ℝ)) := by
      dsimp [δ]
      field_simp
    rw [heq]
    have hn1_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (1 : ℝ) ≤ 4 * (n : ℝ) := by linarith
    exact (div_le_one_of_le₀ h1 (by positivity)).trans (by norm_num)
  have hsymm_diff : (1 - shufAvg (fun i ↦ 1 + X i)).IsHermitian := by
    have hsymm : (1 - shufAvg (fun i ↦ 1 + X i)).IsSymm :=
      isSymm_one.sub (isSymm_shufAvg fun i ↦ isSymm_one.add (hX i))
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hsymm.eq
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hsymm_diff fun v ↦ ?_
  have hQ_quad :
      star v ⬝ᵥ (Q *ᵥ v) = ∑ i, ‖toEuclideanCLM (𝕜 := ℝ) (X i) (WithLp.toLp 2 v)‖ ^ 2 := by
    dsimp [Q]
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp only [sq, ← mulVec_mulVec, star_trivial, Real.norm_eq_abs]
    rw [dotProduct_mulVec, ← mulVec_transpose, (hX i).eq, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ (abs_mul_abs_self ((X i *ᵥ v) j)).symm
  let qv : ℝ := ∑ i, ‖toEuclideanCLM (𝕜 := ℝ) (X i) (WithLp.toLp 2 v)‖ ^ 2
  have hqv_nonneg : 0 ≤ qv := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hfirst := dotProduct_sub_half_sq_mulVec_ge hT_nonneg hT_norm hnδ_le v
  have hfirst_nonneg : 0 ≤ star v ⬝ᵥ ((T - (2 : ℝ)⁻¹ • T ^ 2) *ᵥ v) := hfirst.1.trans hfirst.2
  have htail_lt := sum_descFactorial_div_factorial_mul_pow_lt_one_div_four hn2 hδ₀ (le_refl δ)
  have htail_quad :
      ∑ k ∈ Finset.Icc 3 n, star v ⬝ᵥ (shufElemSymm X k *ᵥ v) ≤ (1 / 4) * qv := by
    calc
      ∑ k ∈ Finset.Icc 3 n, star v ⬝ᵥ (shufElemSymm X k *ᵥ v)
        ≤ ∑ k ∈ Finset.Icc 3 n, |star v ⬝ᵥ (shufElemSymm X k *ᵥ v)| :=
          Finset.sum_le_sum fun k _ ↦ le_abs_self _
      _ ≤ qv * ∑ k ∈ Finset.Icc 3 n,
            ((Nat.descFactorial (n - 1) (k - 1) : ℝ) / k.factorial) * δ ^ (k - 2) :=
          sum_abs_dotProduct_shufElemSymm_mulVec_le hX hδ₀ hnorm v
      _ ≤ qv * (1 / 4) := mul_le_mul_of_nonneg_left htail_lt.le hqv_nonneg
      _ = (1 / 4) * qv := mul_comm _ _
  have hIR := one_sub_shufAvg_one_add hn2 X
  have hIR_rearr :
      1 - shufAvg (fun i ↦ 1 + X i) =
        (T - (2 : ℝ)⁻¹ • T ^ 2) + (2 : ℝ)⁻¹ • Q - ∑ k ∈ Finset.Icc 3 n, shufElemSymm X k := by
    rw [hIR, smul_sub]
    dsimp [T, Q]
    abel
  rw [hIR_rearr]
  simp only [sub_mulVec, add_mulVec, smul_mulVec, sum_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_smul, dotProduct_sum, smul_eq_mul, hQ_quad] at hfirst_nonneg ⊢
  change 0 ≤ _ + 2⁻¹ * qv - _
  linarith

end ShufAvgOneAddBounds

/-! ### Conditioning Threshold, Single-Epoch Reduction, and K-Epoch RS-GD Inequality -/

section RsGdTheorem

/-- Conditioning threshold $\eta_n^{\mathrm{RS\text{-}GD}} = \frac{1}{4n^2 + 1}$ validating the
random-reshuffle versus gradient-descent spectral-norm inequality. -/
noncomputable def rsGdEta (n : ℕ) : ℝ :=
  1 / (4 * (n : ℝ) ^ 2 + 1)

/-- Definitional expansion of `Papers.arxiv_2607_22620.rsGdEta`. -/
theorem rsGdEta_def (n : ℕ) : rsGdEta n = 1 / (4 * (n : ℝ) ^ 2 + 1) := by
  rfl

/-- At `n = 0`, `rsGdEta 0 = 1`. -/
@[simp]
theorem rsGdEta_zero : rsGdEta 0 = 1 := by
  norm_num [rsGdEta_def]

/-- For every `n : ℕ`, `0 < rsGdEta n`. -/
@[simp]
theorem rsGdEta_pos (n : ℕ) : 0 < rsGdEta n := by
  rw [rsGdEta_def]
  positivity

/-- For every `n : ℕ`, `rsGdEta n ≤ 1`. -/
theorem rsGdEta_le_one (n : ℕ) : rsGdEta n ≤ 1 := by
  rw [rsGdEta_def]
  exact div_le_one_of_le₀ (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- For every `n : ℕ`, `rsGdEta n ∈ (0, 1]`. -/
theorem rsGdEta_mem_Ioc (n : ℕ) : rsGdEta n ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨rsGdEta_pos n, rsGdEta_le_one n⟩

/-- For `1 ≤ n`, $\frac{\eta_n}{1 - \eta_n} = \frac{1}{4n^2}$. -/
theorem rsGdEta_div_one_sub {n : ℕ} (hn : 1 ≤ n) :
    rsGdEta n / (1 - rsGdEta n) = 1 / (4 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [rsGdEta_def]
  field_simp
  ring

section SingleEpochAndMultiEpoch

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-epoch Loewner bounds: for `2 ≤ n` and symmetric matrices `A i` satisfying
`(1 - rsGdEta n) • 1 ≤ A i ≤ 1`, one has
`0 ≤ shufAvg A` and `shufAvg A ≤ (‖gradAvg A‖ ^ n) • 1`. -/
theorem shufAvg_loewner_bounds_of_rsGdEta (hn : 2 ≤ n) {A : Fin n → Matrix ι ι ℝ}
    (hA : ∀ i, (A i).IsSymm)
    (hcond : ∀ i, (1 - rsGdEta n) • (1 : Matrix ι ι ℝ) ≤ A i ∧ A i ≤ 1) :
    0 ≤ shufAvg A ∧ shufAvg A ≤ (‖gradAvg A‖ ^ n) • 1 := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · have : Subsingleton (Matrix ι ι ℝ) := ⟨fun M N ↦ by ext i; exact hE.elim i⟩
    rw [Subsingleton.elim (shufAvg A) 0,
      Subsingleton.elim ((‖gradAvg A‖ ^ n) • (1 : Matrix ι ι ℝ)) 0]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨i₀⟩ := hNE
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  set η : ℝ := rsGdEta n
  have hη_pos : 0 < η := rsGdEta_pos n
  have h1η_pos : 0 < 1 - η := by
    dsimp [η]
    rw [rsGdEta_def]
    have hden : (0 : ℝ) < 4 * (n : ℝ) ^ 2 + 1 := by positivity
    rw [sub_pos, div_lt_one hden]
    linarith [sq_pos_of_pos hn_pos]
  let G : Matrix ι ι ℝ := gradAvg A
  let ρ : ℝ := ‖G‖
  have hG_lo : (1 - η) • (1 : Matrix ι ι ℝ) ≤ G := by
    dsimp [G]
    rw [gradAvg_def, Matrix.le_iff]
    have hsum_psd : (∑ i : Fin n, (A i - (1 - η) • (1 : Matrix ι ι ℝ))).PosSemidef :=
      posSemidef_sum _ fun i _ ↦ Matrix.le_iff.mp (hcond i).1
    have hsmul_psd := hsum_psd.smul (inv_nonneg.mpr hn_pos.le)
    have hrew : (n : ℝ)⁻¹ • ∑ i : Fin n, (A i - (1 - η) • (1 : Matrix ι ι ℝ)) =
        (n : ℝ)⁻¹ • (∑ i : Fin n, A i) - (1 - η) • (1 : Matrix ι ι ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_mul]
    rwa [hrew] at hsmul_psd
  have hG_hi : G ≤ 1 := by
    dsimp [G]
    rw [gradAvg_def, Matrix.le_iff]
    have hsum_psd : (∑ i : Fin n, ((1 : Matrix ι ι ℝ) - A i)).PosSemidef :=
      posSemidef_sum _ fun i _ ↦ Matrix.le_iff.mp (hcond i).2
    have hsmul_psd := hsum_psd.smul (inv_nonneg.mpr hn_pos.le)
    have hrew : (n : ℝ)⁻¹ • ∑ i : Fin n, ((1 : Matrix ι ι ℝ) - A i) =
        1 - (n : ℝ)⁻¹ • ∑ i : Fin n, A i := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
    rwa [hrew] at hsmul_psd
  have hG_nonneg : 0 ≤ G :=
    (PosSemidef.one.smul h1η_pos.le).nonneg.trans hG_lo
  have hρ_le_one : ρ ≤ 1 :=
    l2_opNorm_le_of_nonneg_of_le_smul_one hG_nonneg zero_le_one
      (by simpa only [one_smul] using hG_hi)
  have hG_le_ρ : G ≤ ρ • (1 : Matrix ι ι ℝ) :=
    (IsSymm.loewner_bounds_of_l2_opNorm_le (isSymm_gradAvg hA) (le_refl ρ)).2
  have hρ_ge : 1 - η ≤ ρ := by
    have hle : (1 - η) • (1 : Matrix ι ι ℝ) ≤ ρ • (1 : Matrix ι ι ℝ) := hG_lo.trans hG_le_ρ
    have hpsd : ((ρ - (1 - η)) • (1 : Matrix ι ι ℝ)).PosSemidef := by
      simpa only [sub_smul] using Matrix.le_iff.mp hle
    have hquad := hpsd.dotProduct_mulVec_nonneg (Pi.single i₀ (1 : ℝ))
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, star_trivial, smul_eq_mul,
      dotProduct_single_one, Pi.single_eq_same, mul_one] at hquad
    linarith
  have hρ_pos : 0 < ρ := h1η_pos.trans_le hρ_ge
  let X : Fin n → Matrix ι ι ℝ := fun i ↦ ρ⁻¹ • A i - 1
  have hX_symm : ∀ i, (X i).IsSymm := fun i ↦ ((hA i).smul ρ⁻¹).sub isSymm_one
  have h1X : (fun i ↦ (1 : Matrix ι ι ℝ) + X i) = fun i ↦ ρ⁻¹ • A i := by
    ext i r s
    simp [X]
  have hX_avg : gradAvg (fun i ↦ 1 + X i) ≤ 1 := by
    rw [h1X, gradAvg_smul, Matrix.le_iff]
    have hpsd := (Matrix.le_iff.mp hG_le_ρ).smul (inv_nonneg.mpr hρ_pos.le)
    simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul] using hpsd
  have hX_norm : ∀ i, ‖X i‖ ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    intro i
    rw [← rsGdEta_div_one_sub hn1]
    change ‖X i‖ ≤ η / (1 - η)
    have hδ_nonneg : 0 ≤ η / (1 - η) := div_nonneg hη_pos.le h1η_pos.le
    refine l2_opNorm_le_of_loewner_bounds hδ_nonneg ?_ ?_
    · have hAi_lo : (ρ⁻¹ * (1 - η) - 1) • (1 : Matrix ι ι ℝ) ≤ X i := by
        rw [Matrix.le_iff]
        have hpsd := (Matrix.le_iff.mp (hcond i).1).smul (inv_nonneg.mpr hρ_pos.le)
        have hrew : ρ⁻¹ • (A i - (1 - η) • (1 : Matrix ι ι ℝ)) =
            X i - (ρ⁻¹ * (1 - η) - 1) • (1 : Matrix ι ι ℝ) := by
          dsimp [X]
          rw [smul_sub, smul_smul, sub_smul, one_smul]
          abel
        rwa [hrew] at hpsd
      have hscalar_lo : -(η / (1 - η)) ≤ ρ⁻¹ * (1 - η) - 1 := by
        have hinv_ge : 1 ≤ ρ⁻¹ := one_le_inv₀ hρ_pos |>.mpr hρ_le_one
        have hstep1 : 1 - η ≤ ρ⁻¹ * (1 - η) := by nlinarith
        have hstep2 : -(η / (1 - η)) ≤ -η := by
          rw [neg_le_neg_iff]
          exact le_div_self hη_pos.le h1η_pos (by linarith)
        linarith
      refine (?_ : -((η / (1 - η)) • (1 : Matrix ι ι ℝ)) ≤
        (ρ⁻¹ * (1 - η) - 1) • (1 : Matrix ι ι ℝ)).trans hAi_lo
      rw [Matrix.le_iff, ← neg_smul, ← sub_smul]
      exact PosSemidef.one.smul (sub_nonneg.mpr hscalar_lo)
    · have hAi_hi : X i ≤ (ρ⁻¹ - 1) • (1 : Matrix ι ι ℝ) := by
        rw [Matrix.le_iff]
        have hpsd := (Matrix.le_iff.mp (hcond i).2).smul (inv_nonneg.mpr hρ_pos.le)
        have hrew : ρ⁻¹ • ((1 : Matrix ι ι ℝ) - A i) =
            (ρ⁻¹ - 1) • (1 : Matrix ι ι ℝ) - X i := by
          dsimp [X]
          rw [smul_sub, sub_smul, one_smul]
          abel
        rwa [hrew] at hpsd
      have hscalar_hi : ρ⁻¹ - 1 ≤ η / (1 - η) := by
        have hinv_le : ρ⁻¹ ≤ (1 - η)⁻¹ := inv_anti₀ h1η_pos hρ_ge
        have heq : (1 - η)⁻¹ - 1 = η / (1 - η) := by
          field_simp
          ring
        linarith
      refine hAi_hi.trans ?_
      rw [Matrix.le_iff, ← sub_smul]
      exact PosSemidef.one.smul (sub_nonneg.mpr hscalar_hi)
  obtain ⟨hR_lo, hR_hi⟩ := shufAvg_one_add_bounds hn1 hX_symm hX_avg hX_norm
  rw [h1X, shufAvg_smul] at hR_lo hR_hi
  have hρn_pos : 0 < ρ ^ n := pow_pos hρ_pos n
  have hcancel : (ρ ^ n) • ((ρ⁻¹ ^ n) • shufAvg A) = shufAvg A := by
    rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hρ_pos.ne', one_pow, one_smul]
  refine ⟨?_, ?_⟩
  · have hpsd := (Matrix.nonneg_iff_posSemidef.mp hR_lo).smul hρn_pos.le
    simpa only [hcancel] using hpsd.nonneg
  · rw [Matrix.le_iff]
    have hpsd := (Matrix.le_iff.mp hR_hi).smul hρn_pos.le
    simpa only [smul_sub, hcancel] using hpsd

/-- Single-epoch spectral-norm bound: for `2 ≤ n` and symmetric matrices `A i` satisfying
`(1 - rsGdEta n) • 1 ≤ A i ≤ 1`, one has `‖shufAvg A‖ ≤ ‖gradAvg A‖ ^ n`. -/
theorem norm_shufAvg_le_norm_gradAvg_pow (hn : 2 ≤ n) {A : Fin n → Matrix ι ι ℝ}
    (hA : ∀ i, (A i).IsSymm)
    (hcond : ∀ i, (1 - rsGdEta n) • (1 : Matrix ι ι ℝ) ≤ A i ∧ A i ≤ 1) :
    ‖shufAvg A‖ ≤ ‖gradAvg A‖ ^ n := by
  obtain ⟨hlo, hhi⟩ := shufAvg_loewner_bounds_of_rsGdEta hn hA hcond
  exact l2_opNorm_le_of_nonneg_of_le_smul_one hlo (pow_nonneg (norm_nonneg _) n) hhi

/-- Single-epoch operator-power comparison: for `2 ≤ n` and symmetric matrices `A i` satisfying
`(1 - rsGdEta n) • 1 ≤ A i ≤ 1`, one has `‖shufAvg A‖ ≤ ‖gradAvg A ^ n‖`. -/
theorem norm_shufAvg_le_norm_pow_gradAvg (hn : 2 ≤ n) {A : Fin n → Matrix ι ι ℝ}
    (hA : ∀ i, (A i).IsSymm)
    (hcond : ∀ i, (1 - rsGdEta n) • (1 : Matrix ι ι ℝ) ≤ A i ∧ A i ≤ 1) :
    ‖shufAvg A‖ ≤ ‖gradAvg A ^ n‖ := by
  rw [IsSymm.l2_opNorm_pow (isSymm_gradAvg hA) (by omega)]
  exact norm_shufAvg_le_norm_gradAvg_pow hn hA hcond

end SingleEpochAndMultiEpoch

/-- Random-reshuffle versus gradient-descent spectral-norm inequality: for `2 ≤ n`, `1 ≤ K`, and
every family of real symmetric matrices `A : Fin n → Matrix ι ι ℝ` satisfying
`(1 - rsGdEta n) • 1 ≤ A i ≤ 1`, one has
`‖randomReshuffleOp A K‖ ≤ ‖gradDescentOp A K‖`. -/
theorem norm_randomReshuffleOp_le_gradDescentOp {n K : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (hn : 2 ≤ n) (hK : 1 ≤ K)
    {A : Fin n → Matrix ι ι ℝ} (hA : ∀ i, (A i).IsSymm)
    (hcond : ∀ i, (1 - rsGdEta n) • (1 : Matrix ι ι ℝ) ≤ A i ∧ A i ≤ 1) :
    ‖randomReshuffleOp A K‖ ≤ ‖gradDescentOp A K‖ := by
  have hnK : 1 ≤ n * K := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  rw [randomReshuffleOp_def, gradDescentOp_def, IsSymm.l2_opNorm_pow (isSymm_shufAvg hA) hK,
    IsSymm.l2_opNorm_pow (isSymm_gradAvg hA) hnK, pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_shufAvg_le_norm_gradAvg_pow hn hA hcond) K

/-- For every `2 ≤ n`, `1 ≤ K`, and dimension `d`, the constant `rsGdEta n = 1 / (4 * n ^ 2 + 1)`
lies in `(0, 1]` and validates the spectral-norm inequality
`‖randomReshuffleOp A K‖ ≤ ‖gradDescentOp A K‖` for all real symmetric `d × d` matrices `A i`
satisfying `(1 - rsGdEta n) • 1 ≤ A i ≤ 1`. -/
theorem rsGd_inequality_holds {n K : ℕ} (hn : 2 ≤ n) (hK : 1 ≤ K) (d : ℕ) :
    rsGdEta n ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ A : Fin n → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, (A i).IsSymm) →
        (∀ i, (1 - rsGdEta n) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A i ∧ A i ≤ 1) →
        ‖randomReshuffleOp A K‖ ≤ ‖gradDescentOp A K‖ :=
  ⟨rsGdEta_mem_Ioc n, fun _ hA hcond ↦ norm_randomReshuffleOp_le_gradDescentOp hn hK hA hcond⟩

/-- Concrete non-commuting intended-domain witness at `n = 2`, `d = 2`: there exist two explicit
non-commuting `2 × 2` real symmetric positive-definite matrices `A 0` and `A 1` satisfying the
conditioning bounds `(1 - rsGdEta 2) • 1 ≤ A i ≤ 1` (`16 / 17 • 1 ≤ A i ≤ 1`). -/
theorem exists_noncomm_posDef_rsGdEta_two :
    ∃ A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i, (A i).IsSymm) ∧
      (∀ i, (A i).PosDef) ∧
      (∀ i, (1 - rsGdEta 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A i ∧ A i ≤ 1) ∧
      A 0 * A 1 ≠ A 1 * A 0 := by
  let d₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 16 / 17
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ↦ if k = 0 then Matrix.diagonal d₀ else 1 - (1 / 34 : ℝ) • J
  have heta2 : 1 - rsGdEta 2 = 16 / 17 := by
    norm_num [rsGdEta_def]
  have hJ_symm : J.IsSymm := by
    ext i j
    simp [J]
  have hA1_lo_psd : ((1 - (1 / 34 : ℝ) • J) - (16 / 17 : ℝ) • 1).PosSemidef := by
    have hH :
        ((1 - (1 / 34 : ℝ) • J) -
          (16 / 17 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian := by
      have hS :
          ((1 - (1 / 34 : ℝ) • J) -
            (16 / 17 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm :=
        (isSymm_one.sub (hJ_symm.smul _)).sub (isSymm_one.smul _)
      simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hS.eq
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
    have hquad :
        star v ⬝ᵥ (((1 - (1 / 34 : ℝ) • J) - (16 / 17 : ℝ) • 1) *ᵥ v) =
          (1 / 34 : ℝ) * (v 0 - v 1) ^ 2 := by
      simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hquad]
    positivity
  have hA1_hi_psd : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 - (1 / 34 : ℝ) • J)).PosSemidef := by
    have hH : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 - (1 / 34 : ℝ) • J)).IsHermitian := by
      have hS : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 - (1 / 34 : ℝ) • J)).IsSymm :=
        isSymm_one.sub (isSymm_one.sub (hJ_symm.smul _))
      simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hS.eq
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
    have hquad :
        star v ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 - (1 / 34 : ℝ) • J)) *ᵥ v) =
          (1 / 34 : ℝ) * (v 0 + v 1) ^ 2 := by
      simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hquad]
    positivity
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact isSymm_diagonal d₀
    · exact isSymm_one.sub (hJ_symm.smul _)
  · intro i
    fin_cases i
    · refine PosDef.diagonal fun j ↦ ?_
      fin_cases j <;> norm_num [d₀]
    · have hpd : ((16 / 17 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
        PosDef.one.smul (by norm_num)
      have hdecomp : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 34 : ℝ) • J =
          (16 / 17 : ℝ) • 1 + ((1 - (1 / 34 : ℝ) • J) - (16 / 17 : ℝ) • 1) := by
        abel
      simpa [A, hdecomp] using hpd.add_posSemidef hA1_lo_psd
  · intro i
    rw [heta2]
    fin_cases i
    · dsimp [A]
      refine ⟨?_, ?_⟩
      · rw [Matrix.le_iff]
        have hdiag : Matrix.diagonal d₀ - (16 / 17 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
            Matrix.diagonal (fun j ↦ d₀ j - 16 / 17) := by
          ext r s
          by_cases hrs : r = s <;> simp [hrs, Matrix.diagonal]
        rw [hdiag, posSemidef_diagonal_iff]
        intro j
        fin_cases j <;> norm_num [d₀]
      · rw [Matrix.le_iff]
        have hdiag : (1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.diagonal d₀ =
            Matrix.diagonal (fun j ↦ 1 - d₀ j) := by
          ext r s
          by_cases hrs : r = s <;> simp [hrs, Matrix.diagonal]
        rw [hdiag, posSemidef_diagonal_iff]
        intro j
        fin_cases j <;> norm_num [d₀]
    · dsimp [A]
      exact ⟨Matrix.le_iff.mpr hA1_lo_psd, Matrix.le_iff.mpr hA1_hi_psd⟩
  · intro hcomm
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hcomm
    simp [A, d₀, J, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01

end RsGdTheorem

end Papers.arxiv_2607_22620
