module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abigail Langbridge, Martin Corless, Robert
   Shorten, "Sinkhorn-Knopp balancing with generalised martingale-type constraints",
   arXiv:2606.26739, https://arxiv.org/abs/2606.26739. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26739.CyclicBregman

/-!
# General Constrained Optimal Transport Scaling Algorithms (Algorithms 1, 2, 5, 6)

Interior exponential scaling characterisation (`Lemma 2bGen`), cyclic multiplier updates and
cumulative dual scaling algorithms (`Algorithms 5 and 6`) for general weighted KL minimisation
(`Theorem 3`), and their slack-variable instances (`Algorithms 1 and 2`) for regularised optimal
transport with linear equality and KL-penalised constraints (`Theorem 1`).

## Main declarations

- `isMinOn_genOTObj_iff_exists_scaling`: Lemma `2bGen`, dual multiplier
  characterisation of interior minimisers of the generalised constrained OT problem
  `\eqref{eq:GenOpt2}`.
- `alg5StepMult`, `alg5Seq`, `alg5Seq_eq_cyclicKLSeq`, `tendsto_alg5Seq_and_isMinOn`: Algorithm 5
  (Eqs. `(47)`--`(49)`), equivalence with cyclic KL projections, and Theorem 3.
- `alg6DualSeq`, `alg6PrimalSeq`, `alg6PrimalSeq_eq_alg5Seq`, `tendsto_alg6PrimalSeq_and_isMinOn`:
  Algorithm 6 (Eqs. `(50)`--`(52)`), cumulative dual variable equivalence with Algorithm 5, and
  convergence.
- `alg1StepMult`, `alg1Seq`, `tendsto_alg1Seq_and_isMinOn`: Algorithm 1 (Eqs. `(23)`--`(26)`) and
  Theorem 1, proving convergence of `(T(k), b(k))` to the unique minimiser
  of `\eqref{eq:GenOpt2}`.
- `alg2DualSeq`, `alg2PlanSeq`, `alg2PlanSeq_eq_alg1Seq`, `tendsto_alg2PlanSeq_and_isMinOn`:
  Algorithm 2 (Eqs. `(27)`--`(30)`) and its convergence to the unique minimiser of
  `\eqref{eq:GenOpt2}`.

## Source correspondence

- `arxiv.tex` (`arXiv:2606.26739`): Section 3
  (`\label{sec:algore's_favorite_dance}`, Algorithms 1--2, Theorem 1 `\label{th:Genal1}`), Section 4
  (Lemma `2bGen` `\label{lem:lem2bGen}`), and Section 5 (`\label{sec:Proof}`, Algorithms 5--6,
  Theorem 3 `\label{th:Genal}`, Subsection 5.1 `\label{sec:prth1}`).

## Formalization Notes

- Theorems 1 (`\label{th:Genal1}`, line 624) and 3 (`\label{th:Genal}`, line 1667) require
  single-constraint interior feasibility (`HasInteriorKLProjections`) in addition to joint
  feasibility so that positive step multipliers exist at every iteration; see
  `README.md#formalization-notes`.
- Lemma `2bGen` (`\label{lem:lem2bGen}`, line 1190) uses nonnegativity and nontriviality
  `∃ (i,j) ∈ Z, a^l_{ij} > 0` for the soft-constraint rows `l ≤ N₁` (line 1234) so that the
  associated slack variables are strictly positive.
-/

@[expose] public section

open Filter Finset Matrix Optimization Real Set Topology

namespace Papers.arxiv_2606_26739

/-! ### Lemma 2bGen: Dual Multiplier Characterisation for General OT -/

section Lemma2bGen

/-- **Lemma `2bGen`**: Under interior coordinate feasibility on `Z` and
positivity/nontriviality of the soft-constraint coefficients `a^l` (`l < N₁`), an allowable plan
`Tstar ∈ AllowablePlans Z` is a feasible minimiser of `genOTObj Z K a btilde γ N₁` over
`GenOTFeasibleSet Z a btilde N₁` if and only if there exist positive scalars `d : Fin N → ℝ`
such that `Tstar i j = (∏ l, d l ^ (a l i j)) * K i j` on `Z` and the dual equations
`\eqref{eq:dconst3}`--`\eqref{eq:dconst4}` hold. -/
theorem isMinOn_genOTObj_iff_exists_scaling {ι κ : Type*} {N N₁ : ℕ} (hN : N₁ ≤ N)
    {Z : Finset (ι × κ)} {K : Matrix ι κ ℝ} (hK : ∀ p ∈ Z, 0 < K p.1 p.2)
    {a : Fin N → Matrix ι κ ℝ} {btilde γ : Fin N → ℝ}
    (ha_nonneg : ∀ l : Fin N₁, ∀ p ∈ Z, 0 ≤ a (Fin.castLE hN l) p.1 p.2)
    (ha_pos : ∀ l : Fin N₁, ∃ p ∈ Z, 0 < a (Fin.castLE hN l) p.1 p.2)
    (hbtilde_pos : ∀ l : Fin N₁, 0 < btilde (Fin.castLE hN l))
    (hγ_pos : ∀ l : Fin N₁, 0 < γ (Fin.castLE hN l))
    (hint : ∀ p ∈ Z, ∃ T ∈ GenOTFeasibleSet Z a btilde N₁, 0 < T p.1 p.2)
    {Tstar : Matrix ι κ ℝ} (hTstar_allow : Tstar ∈ AllowablePlans Z) :
    (IsMinOn (genOTObj Z K a btilde γ N₁) (GenOTFeasibleSet Z a btilde N₁) Tstar ∧
      SatisfiesGenConst Z a btilde N₁ Tstar) ↔
    (∃ d : Fin N → ℝ, (∀ l : Fin N, 0 < d l) ∧
      (∀ p ∈ Z, Tstar p.1 p.2 = (∏ l : Fin N, (d l) ^ (a l p.1 p.2)) * K p.1 p.2) ∧
      (∀ l : Fin N₁,
        ∑ p ∈ Z, a (Fin.castLE hN l) p.1 p.2 *
          ((∏ l' : Fin N, (d l') ^ (a l' p.1 p.2)) * K p.1 p.2) =
        (d (Fin.castLE hN l)) ^ (-1 / γ (Fin.castLE hN l)) * btilde (Fin.castLE hN l)) ∧
      (∀ l : Fin N, N₁ ≤ l.val →
        ∑ p ∈ Z, a l p.1 p.2 *
          ((∏ l' : Fin N, (d l') ^ (a l' p.1 p.2)) * K p.1 p.2) = btilde l)) := by
  classical
  let V := {p // p ∈ Z} ⊕ Fin N₁
  let embed : Matrix ι κ ℝ × (Fin N₁ → ℝ) → (V → ℝ) := fun q ↦
    Sum.elim (fun p : Z ↦ q.1 p.1.1 p.1.2) q.2
  let proj : (V → ℝ) → Matrix ι κ ℝ × (Fin N₁ → ℝ) := fun v ↦
    (Matrix.of fun i j ↦ if h : (i, j) ∈ Z then v (Sum.inl ⟨(i, j), h⟩) else 0,
     fun l ↦ v (Sum.inr l))
  let a_vec : Fin N → V → ℝ := fun l ↦
    Sum.elim (fun p : Z ↦ a l p.1.1 p.1.2)
      (fun m : Fin N₁ ↦ if l.val = m.val then -1 else 0)
  let b_vec : Fin N → ℝ := fun l ↦ if l.val < N₁ then 0 else btilde l
  let xtilde : V → ℝ :=
    Sum.elim (fun p : Z ↦ K p.1.1 p.1.2) (fun l ↦ btilde (Fin.castLE hN l))
  let γ_vec : V → ℝ := Sum.elim (fun _ : Z ↦ 1) (fun l ↦ γ (Fin.castLE hN l))
  have hxtilde_pos : xtilde ∈ PosOrthant V := by
    rintro (p | l)
    · exact hK p.1 p.2
    · exact hbtilde_pos l
  have hγ_vec_pos : ∀ v : V, 0 < γ_vec v := by
    rintro (p | l)
    · exact zero_lt_one
    · exact hγ_pos l
  have h_lin_eq : ∀ (v : V → ℝ) (l : Fin N),
      ∑ w : V, a_vec l w * v w =
        (∑ p : Z, a l p.1.1 p.1.2 * v (Sum.inl p)) -
          if hlt : l.val < N₁ then v (Sum.inr ⟨l.val, hlt⟩) else 0 := by
    intro v l
    rw [Fintype.sum_sum_type]
    congr 1
    by_cases hlt : l.val < N₁
    · simp only [dite_eq_left hlt]
      have hsingle : ∑ m : Fin N₁,
          a_vec l (Sum.inr m) * v (Sum.inr m) =
          -v (Sum.inr ⟨l.val, hlt⟩) := by
        have hsplit : ∀ m ∈ (Finset.univ : Finset (Fin N₁)),
            a_vec l (Sum.inr m) * v (Sum.inr m) =
              if m = ⟨l.val, hlt⟩ then -v (Sum.inr m) else 0 := by
          intro m _
          by_cases hm : m = ⟨l.val, hlt⟩
          · subst hm; simp [a_vec]
          · have hne : l.val ≠ m.val := fun h ↦ hm (Fin.ext h.symm)
            simp [a_vec, hm, hne]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_eq']
        simp
      rw [hsingle]
    · simp only [dite_eq_right hlt, neg_zero]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hne : l.val ≠ m.val := fun h ↦ hlt (h ▸ m.isLt)
      simp [a_vec, ite_eq_right hne]
  have h_lin_soft : ∀ (v : V → ℝ) (l : Fin N₁),
      ∑ w : V, a_vec (Fin.castLE hN l) w * v w =
        (∑ p : Z, a (Fin.castLE hN l) p.1.1 p.1.2 * v (Sum.inl p)) - v (Sum.inr l) := by
    intro v l
    rw [h_lin_eq]
    simp only [Fin.val_castLE, dite_eq_left l.isLt]
  have h_lin_hard : ∀ (v : V → ℝ) (l : Fin N), N₁ ≤ l.val →
      ∑ w : V, a_vec l w * v w = ∑ p : Z, a l p.1.1 p.1.2 * v (Sum.inl p) := by
    intro v l hl
    rw [h_lin_eq]
    simp only [dite_eq_right (not_lt.mpr hl), sub_zero]
  have h_all_eq_iff : ∀ v : V → ℝ,
      (∀ l : Fin N, ∑ w : V, a_vec l w * v w = b_vec l) ↔
        ((∀ l : Fin N₁,
            (∑ p : Z, a (Fin.castLE hN l) p.1.1 p.1.2 * v (Sum.inl p)) - v (Sum.inr l) = 0) ∧
          (∀ l : Fin N, N₁ ≤ l.val →
            ∑ p : Z, a l p.1.1 p.1.2 * v (Sum.inl p) = btilde l)) := by
    intro v
    constructor
    · intro hall
      refine ⟨fun l ↦ ?_, fun l hl ↦ ?_⟩
      · have h1 := hall (Fin.castLE hN l)
        dsimp [b_vec] at h1
        rw [h_lin_soft] at h1
        simp only [ite_eq_left l.isLt] at h1
        exact h1
      · have h1 := hall l
        dsimp [b_vec] at h1
        rw [h_lin_hard v l hl] at h1
        simp only [ite_eq_right (not_lt.mpr hl)] at h1
        exact h1
    · rintro ⟨hsoft, hhard⟩ l
      dsimp [b_vec]
      by_cases hlt : l.val < N₁
      · simp only [ite_eq_left hlt]
        have h1 := hsoft ⟨l.val, hlt⟩
        rw [← h_lin_soft] at h1
        exact h1
      · simp only [ite_eq_right hlt, h_lin_hard v l (not_lt.mp hlt)]
        exact hhard l (not_lt.mp hlt)
  have hweighted_eq : ∀ q : Matrix ι κ ℝ × (Fin N₁ → ℝ),
      weightedKL γ_vec (embed q) xtilde = genOTSlackObj Z K btilde γ hN q.1 q.2 := by
    intro q
    rw [weightedKL_def, Fintype.sum_sum_type, genOTSlackObj_def, matrixKL_def]
    congr 1
    rw [← Finset.sum_attach Z]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [γ_vec, embed, xtilde, Sum.elim_inl]
    exact one_mul _
  have h_embed_mem : ∀ q ∈ GenOTSlackFeasibleSet Z a btilde hN,
      embed q ∈ NonnegOrthant V ∩ {v | ∀ l : Fin N, ∑ w : V, a_vec l w * v w = b_vec l} := by
    intro q hq
    refine ⟨?_, (h_all_eq_iff (embed q)).mpr ⟨fun l ↦ ?_, fun l hl ↦ ?_⟩⟩
    · rintro (p | l)
      · exact hq.1.1 p.1.1 p.1.2
      · exact hq.2.1 l
    · have h1 := hq.2.2.1 l
      rw [← Finset.sum_attach Z] at h1
      exact h1
    · have h2 := hq.2.2.2 l hl
      rw [← Finset.sum_attach Z] at h2
      exact h2
  have h_proj_mem : ∀ v ∈ NonnegOrthant V ∩ {v | ∀ l : Fin N, ∑ w : V, a_vec l w * v w = b_vec l},
      proj v ∈ GenOTSlackFeasibleSet Z a btilde hN := by
    intro v hv
    obtain ⟨hsoft, hhard⟩ := (h_all_eq_iff v).mp hv.2
    refine ⟨⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩, fun l ↦ hv.1 (Sum.inr l), ⟨fun l ↦ ?_, fun l hl ↦ ?_⟩⟩
    · dsimp [proj]; split_ifs with h
      · exact hv.1 (Sum.inl ⟨(i, j), h⟩)
      · exact le_rfl
    · simp [proj, hij]
    · have h1 := hsoft l
      rw [← Finset.sum_attach Z]
      simpa [proj] using h1
    · have h2 := hhard l hl
      rw [← Finset.sum_attach Z]
      simpa [proj] using h2
  have h_embed_proj : ∀ v : V → ℝ, embed (proj v) = v := by
    intro v; ext x; cases x <;> simp [embed, proj]
  have hint_V : ∀ w : V, ∃ v ∈ NonnegOrthant V,
      (∀ l : Fin N, ∑ u : V, a_vec l u * v u = b_vec l) ∧ 0 < v w := by
    intro w
    by_cases hZ : Z.Nonempty
    · choose T_p hTp_mem hTp_pos using hint
      let c : ℝ := (Z.card : ℝ)⁻¹
      have hc_pos : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hZ))
      let T_all : Matrix ι κ ℝ :=
        Matrix.of fun i j ↦ ∑ p ∈ Z.attach, c * T_p p.1 p.2 i j
      have hT_all_mem : T_all ∈ GenOTFeasibleSet Z a btilde N₁ := by
        have hsum_c : ∑ p ∈ Z.attach, c = 1 := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
          exact mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (Finset.card_pos.mpr hZ).ne')
        have hconv := (convex_genOTFeasibleSet Z a btilde N₁).sum_mem
          (fun _ _ ↦ hc_pos.le) hsum_c (fun p _ ↦ hTp_mem p.1 p.2)
        have h_eq : (∑ p ∈ Z.attach, c • T_p p.1 p.2) = T_all := by
          ext i j
          simp [T_all, Matrix.sum_apply]
        rwa [h_eq] at hconv
      have hT_all_pos : ∀ p ∈ Z, 0 < T_all p.1 p.2 := by
        intro p hp
        have hterm : c * T_p p hp p.1 p.2 ≤ T_all p.1 p.2 := by
          dsimp [T_all, Matrix.of_apply]
          exact Finset.single_le_sum
            (fun q _ ↦ mul_nonneg hc_pos.le ((hTp_mem q.1 q.2).1.1 p.1 p.2))
            (Finset.mem_attach Z ⟨p, hp⟩)
        exact lt_of_lt_of_le (mul_pos hc_pos (hTp_pos p hp)) hterm
      let b_all : Fin N₁ → ℝ := fun l ↦ ∑ p ∈ Z, a (Fin.castLE hN l) p.1 p.2 * T_all p.1 p.2
      have hb_all_pos : ∀ l : Fin N₁, 0 < b_all l := by
        intro l
        obtain ⟨p₀, hp₀Z, ha₀⟩ := ha_pos l
        exact Finset.sum_pos'
          (fun p hp ↦ mul_nonneg (ha_nonneg l p hp) (hT_all_mem.1.1 p.1 p.2))
          ⟨p₀, hp₀Z, mul_pos ha₀ (hT_all_pos p₀ hp₀Z)⟩
      have hq_all_mem : (T_all, b_all) ∈ GenOTSlackFeasibleSet Z a btilde hN :=
        ⟨hT_all_mem.1, fun l ↦ (hb_all_pos l).le, fun l ↦ sub_self _, hT_all_mem.2⟩
      refine ⟨embed (T_all, b_all), (h_embed_mem _ hq_all_mem).1,
        (h_embed_mem _ hq_all_mem).2, ?_⟩
      rcases w with p | l
      · exact hT_all_pos p.1 p.2
      · exact hb_all_pos l
    · rw [Finset.not_nonempty_iff_eq_empty] at hZ
      subst hZ
      by_cases hN₁ : N₁ = 0
      · subst hN₁
        rcases w with ⟨_, hp⟩ | l
        · simp at hp
        · exact Fin.elim0 l
      · exfalso
        obtain ⟨p, hp, _⟩ := ha_pos ⟨0, Nat.pos_of_ne_zero hN₁⟩
        simp at hp
  let bstar : Fin N₁ → ℝ := fun l ↦ ∑ p ∈ Z, a (Fin.castLE hN l) p.1 p.2 * Tstar p.1 p.2
  have hbstar_nonneg : ∀ l : Fin N₁, 0 ≤ bstar l := fun l ↦
    Finset.sum_nonneg fun p hp ↦ mul_nonneg (ha_nonneg l p hp) (hTstar_allow.1 p.1 p.2)
  have hqstar_nonneg : embed (Tstar, bstar) ∈ NonnegOrthant V := by
    rintro (p | l)
    · exact hTstar_allow.1 p.1.1 p.1.2
    · exact hbstar_nonneg l
  have h_prod_inr : ∀ (d : Fin N → ℝ) (l : Fin N₁),
      (∏ l' : Fin N, (d l') ^ (a_vec l' (Sum.inr l) / γ_vec (Sum.inr l))) *
        xtilde (Sum.inr l) =
      (d (Fin.castLE hN l)) ^ (-1 / γ (Fin.castLE hN l)) * btilde (Fin.castLE hN l) := by
    intro d l
    have hsplit : ∀ l' ∈ (Finset.univ : Finset (Fin N)),
        (d l') ^ (a_vec l' (Sum.inr l) / γ_vec (Sum.inr l)) =
          if l' = Fin.castLE hN l then
            (d (Fin.castLE hN l)) ^ (-1 / γ (Fin.castLE hN l))
          else 1 := by
      intro l' _
      by_cases hl' : l' = Fin.castLE hN l
      · subst hl'
        simp [a_vec, γ_vec]
      · have hne : l'.val ≠ l.val := fun h ↦ hl' (Fin.ext h)
        simp [a_vec, ite_eq_right hne, ite_eq_right hl']
    rw [Finset.prod_congr rfl hsplit, Finset.prod_ite_eq']
    simp [xtilde]
  have h2 := isMinOn_weightedKL_iff_exists_scaling hxtilde_pos hγ_vec_pos a_vec b_vec
    hint_V hqstar_nonneg
  constructor
  · rintro ⟨hTstar_min, hTstar_const⟩
    have hqstar_mem : (Tstar, bstar) ∈ GenOTSlackFeasibleSet Z a btilde hN :=
      ⟨hTstar_allow, hbstar_nonneg, fun l ↦ sub_self _, hTstar_const⟩
    have hqstar_min : IsMinOn (fun q ↦ genOTSlackObj Z K btilde γ hN q.1 q.2)
        (GenOTSlackFeasibleSet Z a btilde hN) (Tstar, bstar) :=
      (isMinOn_genOTObj_iff_slack hN ha_nonneg Tstar).mp hTstar_min
    have hvstar_min : IsMinOn (fun v ↦ weightedKL γ_vec v xtilde)
        (NonnegOrthant V ∩ {v | ∀ l : Fin N, ∑ w : V, a_vec l w * v w = b_vec l})
        (embed (Tstar, bstar)) := by
      intro v hv
      have h1 := hqstar_min (h_proj_mem v hv)
      change genOTSlackObj Z K btilde γ hN (Tstar, bstar).1 (Tstar, bstar).2 ≤
        genOTSlackObj Z K btilde γ hN (proj v).1 (proj v).2 at h1
      rw [← hweighted_eq (proj v), h_embed_proj v, ← hweighted_eq (Tstar, bstar)] at h1
      exact h1
    obtain ⟨d, hd_pos, hform_V, hfeas_V⟩ :=
      h2.mp ⟨hvstar_min, (h_embed_mem (Tstar, bstar) hqstar_mem).2⟩
    obtain ⟨hsoft_V, hhard_V⟩ := (h_all_eq_iff (embed (Tstar, bstar))).mp hfeas_V
    have hTform : ∀ p ∈ Z, Tstar p.1 p.2 = (∏ l : Fin N, (d l) ^ (a l p.1 p.2)) * K p.1 p.2 := by
      intro p hp
      have h1 := hform_V (Sum.inl ⟨p, hp⟩)
      simpa [embed, a_vec, γ_vec, xtilde] using h1
    refine ⟨d, hd_pos, hTform, fun l ↦ ?_, fun l hl ↦ ?_⟩
    · have hbform : bstar l =
          (d (Fin.castLE hN l)) ^ (-1 / γ (Fin.castLE hN l)) * btilde (Fin.castLE hN l) := by
        have h1 := hform_V (Sum.inr l)
        rw [h_prod_inr] at h1
        exact h1
      have hsum_eq : ∑ p ∈ Z, a (Fin.castLE hN l) p.1 p.2 *
          ((∏ l' : Fin N, (d l') ^ (a l' p.1 p.2)) * K p.1 p.2) = bstar l := by
        dsimp [bstar]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [← hTform p hp]
      rw [hsum_eq, hbform]
    · have h1 := hhard_V l hl
      rw [← Finset.sum_attach Z]
      refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ ?_) h1
      rw [← hTform p.1 p.2]
      rfl
  · rintro ⟨d, hd_pos, hTform, hd_soft, hd_hard⟩
    have hTstar_const : SatisfiesGenConst Z a btilde N₁ Tstar := by
      intro l hl
      refine Eq.trans (Finset.sum_congr rfl fun p hp ↦ ?_) (hd_hard l hl)
      rw [hTform p hp]
    have hbstar_eq_form : ∀ l : Fin N₁,
        bstar l =
          (d (Fin.castLE hN l)) ^ (-1 / γ (Fin.castLE hN l)) * btilde (Fin.castLE hN l) := by
      intro l
      calc bstar l = ∑ p ∈ Z, a (Fin.castLE hN l) p.1 p.2 *
              ((∏ l' : Fin N, (d l') ^ (a l' p.1 p.2)) * K p.1 p.2) :=
            Finset.sum_congr rfl fun p hp ↦ by rw [hTform p hp]
        _ = (d (Fin.castLE hN l)) ^ (-1 / γ (Fin.castLE hN l)) * btilde (Fin.castLE hN l) :=
            hd_soft l
    have hqstar_mem : (Tstar, bstar) ∈ GenOTSlackFeasibleSet Z a btilde hN :=
      ⟨hTstar_allow, hbstar_nonneg, fun l ↦ sub_self _, hTstar_const⟩
    have hv_form : ∀ w : V,
        embed (Tstar, bstar) w =
          (∏ l : Fin N, (d l) ^ (a_vec l w / γ_vec w)) * xtilde w := by
      rintro (p | l)
      · simpa [embed, a_vec, γ_vec, xtilde] using hTform p.1 p.2
      · rw [h_prod_inr]
        exact hbstar_eq_form l
    obtain ⟨hv_min, _⟩ := h2.mpr ⟨d, hd_pos, hv_form, (h_embed_mem (Tstar, bstar) hqstar_mem).2⟩
    refine ⟨(isMinOn_genOTObj_iff_slack hN ha_nonneg Tstar).mpr fun q hq ↦ ?_, hTstar_const⟩
    have h1 : weightedKL γ_vec (embed (Tstar, bstar)) xtilde ≤ weightedKL γ_vec (embed q) xtilde :=
      hv_min (h_embed_mem q hq)
    rw [hweighted_eq, hweighted_eq] at h1
    exact h1

end Lemma2bGen

/-! ### Algorithms 5 and 6 and Theorem 3 -/

section Algorithms5And6

variable {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]

/-- Step multiplier `c_l(k+1) > 0` for Algorithm 5 solving
`∑ i, a l i * xhat i * c ^ (a l i / γ i) = btilde l`. -/
noncomputable def alg5StepMult (a : Fin N → ι → ℝ) (btilde : Fin N → ℝ) (γ : ι → ℝ)
    (l : Fin N) (xhat : ι → ℝ) : ℝ := by
  classical
  exact if h : ∃ c : ℝ, 0 < c ∧ ∑ i : ι, a l i * xhat i * c ^ (a l i / γ i) = btilde l then
    h.choose
  else 1

omit [NeZero N] in
theorem alg5StepMult_def (a : Fin N → ι → ℝ) (btilde : Fin N → ℝ) (γ : ι → ℝ)
    (l : Fin N) (xhat : ι → ℝ) :
    alg5StepMult a btilde γ l xhat =
      @dite _ (∃ c : ℝ, 0 < c ∧ ∑ i : ι, a l i * xhat i * c ^ (a l i / γ i) = btilde l)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 1) :=
  rfl

omit [NeZero N] in
theorem alg5StepMult_pos {a : Fin N → ι → ℝ} {btilde : Fin N → ℝ} {γ : ι → ℝ}
    {l : Fin N} {xhat : ι → ℝ}
    (hex : ∃ c : ℝ, 0 < c ∧ ∑ i : ι, a l i * xhat i * c ^ (a l i / γ i) = btilde l) :
    0 < alg5StepMult a btilde γ l xhat := by
  classical
  simp only [alg5StepMult, dite_eq_left hex]
  exact hex.choose_spec.1

omit [NeZero N] in
theorem alg5StepMult_eq {a : Fin N → ι → ℝ} {btilde : Fin N → ℝ} {γ : ι → ℝ}
    {l : Fin N} {xhat : ι → ℝ}
    (hex : ∃ c : ℝ, 0 < c ∧ ∑ i : ι, a l i * xhat i * c ^ (a l i / γ i) = btilde l) :
    ∑ i : ι, a l i * xhat i * (alg5StepMult a btilde γ l xhat) ^ (a l i / γ i) = btilde l := by
  classical
  simp only [alg5StepMult, dite_eq_left hex]
  exact hex.choose_spec.2

/-- **Algorithm 5** (Eqs. `(47)`--`(49)`): cyclic coordinate-scaling sequence
`x(k+1)_i = c_{l_k}(k+1)^{a^{l_k}_i / γ_i} x(k)_i` starting from `x(0) = xtilde`. -/
noncomputable def alg5Seq (a : Fin N → ι → ℝ) (btilde : Fin N → ℝ) (γ : ι → ℝ)
    (xtilde : ι → ℝ) : ℕ → (ι → ℝ)
  | 0 => xtilde
  | k + 1 =>
    let l_k : Fin N := ⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩
    let c := alg5StepMult a btilde γ l_k (alg5Seq a btilde γ xtilde k)
    fun i ↦ c ^ (a l_k i / γ i) * alg5Seq a btilde γ xtilde k i

@[simp]
theorem alg5Seq_zero (a : Fin N → ι → ℝ) (btilde : Fin N → ℝ) (γ : ι → ℝ) (xtilde : ι → ℝ) :
    alg5Seq a btilde γ xtilde 0 = xtilde :=
  rfl

@[simp]
theorem alg5Seq_succ (a : Fin N → ι → ℝ) (btilde : Fin N → ℝ) (γ : ι → ℝ)
    (xtilde : ι → ℝ) (k : ℕ) :
    alg5Seq a btilde γ xtilde (k + 1) =
      let l_k : Fin N := ⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩
      let c := alg5StepMult a btilde γ l_k (alg5Seq a btilde γ xtilde k)
      fun i ↦ c ^ (a l_k i / γ i) * alg5Seq a btilde γ xtilde k i :=
  rfl

/-- Under single-constraint interior feasibility, Algorithm 5 coincides term-by-term with the
cyclic KL projection sequence `cyclicKLSeq`. -/
theorem alg5Seq_eq_cyclicKLSeq {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {a : Fin N → ι → ℝ} {btilde : Fin N → ℝ}
    (hex : ∀ l : Fin N, ∃ x₀ ∈ PosOrthant ι, ∑ i : ι, a l i * x₀ i = btilde l)
    {xtilde : ι → ℝ} (hxtilde : xtilde ∈ PosOrthant ι) (k : ℕ) :
    alg5Seq a btilde γ xtilde k =
      cyclicKLSeq (hasInteriorKLProjections_of_exists_pos hγ hex) xtilde k := by
  let hAss := hasInteriorKLProjections_of_exists_pos hγ hex
  induction k with
  | zero => rfl
  | succ k ih =>
    let l_k : Fin N := ⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩
    have hx_pos : cyclicKLSeq hAss xtilde k ∈ PosOrthant ι :=
      cyclicKLSeq_mem_posOrthant hAss hxtilde k
    have hp_pos : klProjection hAss l_k (cyclicKLSeq hAss xtilde k) ∈ PosOrthant ι :=
      klProjection_mem_posOrthant hAss l_k hx_pos
    have hp_eq : ∑ i : ι, a l_k i * klProjection hAss l_k (cyclicKLSeq hAss xtilde k) i =
        btilde l_k :=
      klProjection_eq hAss l_k hx_pos
    have hp_min : IsMinOn (fun x ↦ weightedKL γ x (cyclicKLSeq hAss xtilde k))
        (NonnegOrthant ι ∩ {x | ∑ i : ι, a l_k i * x i = btilde l_k})
        (klProjection hAss l_k (cyclicKLSeq hAss xtilde k)) :=
      klProjection_isMinOn hAss l_k hx_pos
    have hint_step : ∃ y ∈ PosOrthant ι, ∑ i : ι, a l_k i * y i = btilde l_k :=
      ⟨klProjection hAss l_k (cyclicKLSeq hAss xtilde k), hp_pos, hp_eq⟩
    obtain ⟨c₀, hc₀_pos, hform₀, hsum₀⟩ := (isMinOn_singleConstraint_weightedKL_iff
      hx_pos hγ (a l_k) (btilde l_k) hint_step
      (posOrthant_subset_nonnegOrthant ι hp_pos)).mp ⟨hp_min, hp_eq⟩
    have hex_c : ∃ c : ℝ, 0 < c ∧
        ∑ i : ι, a l_k i * cyclicKLSeq hAss xtilde k i * c ^ (a l_k i / γ i) = btilde l_k :=
      ⟨c₀, hc₀_pos, hsum₀⟩
    set c := alg5StepMult a btilde γ l_k (cyclicKLSeq hAss xtilde k)
    have hc_pos : 0 < c := alg5StepMult_pos hex_c
    have hc_sum : ∑ i : ι, a l_k i * cyclicKLSeq hAss xtilde k i * c ^ (a l_k i / γ i) =
        btilde l_k :=
      alg5StepMult_eq hex_c
    let w : ι → ℝ := fun i ↦ c ^ (a l_k i / γ i) * cyclicKLSeq hAss xtilde k i
    have hw_nonneg : w ∈ NonnegOrthant ι := fun i ↦
      mul_nonneg (Real.rpow_nonneg hc_pos.le _) (hx_pos i).le
    have hw_eq : ∑ i : ι, a l_k i * w i = btilde l_k := by
      calc ∑ i : ι, a l_k i * w i
          = ∑ i : ι, a l_k i * cyclicKLSeq hAss xtilde k i * c ^ (a l_k i / γ i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp [w]; ring
        _ = btilde l_k := hc_sum
    have hw_min : IsMinOn (fun x ↦ weightedKL γ x (cyclicKLSeq hAss xtilde k))
        (NonnegOrthant ι ∩ {x | ∑ i : ι, a l_k i * x i = btilde l_k}) w :=
      ((isMinOn_singleConstraint_weightedKL_iff hx_pos hγ (a l_k) (btilde l_k) hint_step
        hw_nonneg).mpr ⟨c, hc_pos, fun _ ↦ rfl, hc_sum⟩).1
    have hw_unique : w = klProjection hAss l_k (cyclicKLSeq hAss xtilde k) :=
      klProjection_unique hγ hAss l_k hx_pos hw_nonneg hw_eq hw_min
    change (fun i ↦ (alg5StepMult a btilde γ l_k (alg5Seq a btilde γ xtilde k)) ^ (a l_k i / γ i) *
      alg5Seq a btilde γ xtilde k i) = klProjection hAss l_k (cyclicKLSeq hAss xtilde k)
    rw [ih]
    exact hw_unique

/-- **Theorem 3**: Under single-constraint interior feasibility and joint
feasibility of `\eqref{eq:opt0}`, the sequence `alg5Seq` generated by Algorithm 5 converges to
the unique minimizer `xstar ∈ NonnegOrthant ι` of `weightedKL γ · xtilde` over the feasible set. -/
theorem tendsto_alg5Seq_and_isMinOn {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {a : Fin N → ι → ℝ} {btilde : Fin N → ℝ}
    (hex : ∀ l : Fin N, ∃ x₀ ∈ PosOrthant ι, ∑ i : ι, a l i * x₀ i = btilde l)
    {xtilde : ι → ℝ} (hxtilde : xtilde ∈ PosOrthant ι)
    (hfeas : ∃ xbar ∈ NonnegOrthant ι, ∀ l : Fin N, ∑ i : ι, a l i * xbar i = btilde l) :
    ∃ xstar ∈ NonnegOrthant ι,
      Tendsto (alg5Seq a btilde γ xtilde) atTop (nhds xstar) ∧
      (∀ l : Fin N, ∑ i : ι, a l i * xstar i = btilde l) ∧
      IsMinOn (fun x ↦ weightedKL γ x xtilde)
        (NonnegOrthant ι ∩ {x | ∀ l : Fin N, ∑ i : ι, a l i * x i = btilde l}) xstar := by
  let hAss := hasInteriorKLProjections_of_exists_pos hγ hex
  obtain ⟨xstar, hxstar_nonneg, hlim, hfeas_star, hmin_star⟩ :=
    tendsto_cyclicKLSeq_and_isMinOn hγ hAss hxtilde hfeas
  have hseq_eq : alg5Seq a btilde γ xtilde = cyclicKLSeq hAss xtilde :=
    funext (alg5Seq_eq_cyclicKLSeq hγ hex hxtilde)
  rw [hseq_eq]
  exact ⟨xstar, hxstar_nonneg, hlim, hfeas_star, hmin_star⟩

/-- Cumulative dual scaling variables `d_l(k)` for **Algorithm 6** (Eqs. `(50)`--`(52)`). -/
noncomputable def alg6DualSeq (a : Fin N → ι → ℝ) (btilde : Fin N → ℝ) (γ : ι → ℝ)
    (xtilde : ι → ℝ) : ℕ → (Fin N → ℝ)
  | 0 => fun _ ↦ 1
  | k + 1 =>
    let l_k : Fin N := ⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩
    let x_k : ι → ℝ := fun i ↦
      (∏ l : Fin N, (alg6DualSeq a btilde γ xtilde k l) ^ (a l i / γ i)) * xtilde i
    let c := alg5StepMult a btilde γ l_k x_k
    fun l ↦
      if l = l_k then c * alg6DualSeq a btilde γ xtilde k l else alg6DualSeq a btilde γ xtilde k l

/-- Primal iterates `x_i(k) = (∏_l d_l(k)^{a^l_i / γ_i}) xtilde_i` of **Algorithm 6**
(Eq. `(52)`). -/
noncomputable def alg6PrimalSeq (a : Fin N → ι → ℝ) (btilde : Fin N → ℝ) (γ : ι → ℝ)
    (xtilde : ι → ℝ) (k : ℕ) (i : ι) : ℝ :=
  (∏ l : Fin N, (alg6DualSeq a btilde γ xtilde k l) ^ (a l i / γ i)) * xtilde i

/-- Exact equivalence between Algorithm 6 and Algorithm 5: `alg6PrimalSeq` equals `alg5Seq` at
every iteration `k`, and `alg6DualSeq` remains strictly positive. -/
theorem alg6PrimalSeq_eq_alg5Seq {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {a : Fin N → ι → ℝ} {btilde : Fin N → ℝ}
    (hex : ∀ l : Fin N, ∃ x₀ ∈ PosOrthant ι, ∑ i : ι, a l i * x₀ i = btilde l)
    {xtilde : ι → ℝ} (hxtilde : xtilde ∈ PosOrthant ι) :
    ∀ k : ℕ, (∀ l : Fin N, 0 < alg6DualSeq a btilde γ xtilde k l) ∧
      alg6PrimalSeq a btilde γ xtilde k = alg5Seq a btilde γ xtilde k := by
  let hAss := hasInteriorKLProjections_of_exists_pos hγ hex
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ ↦ zero_lt_one, ?_⟩
    ext i
    simp [alg6PrimalSeq, alg6DualSeq]
  | succ k ih =>
    obtain ⟨hd_pos, hx_eq⟩ := ih
    let l_k : Fin N := ⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩
    have hx_pos : alg5Seq a btilde γ xtilde k ∈ PosOrthant ι := by
      rw [alg5Seq_eq_cyclicKLSeq hγ hex hxtilde k]
      exact cyclicKLSeq_mem_posOrthant hAss hxtilde k
    have hex_c : ∃ c : ℝ, 0 < c ∧
        ∑ i : ι, a l_k i * alg5Seq a btilde γ xtilde k i * c ^ (a l_k i / γ i) = btilde l_k := by
      have hp_pos := klProjection_mem_posOrthant hAss l_k hx_pos
      have hp_eq := klProjection_eq hAss l_k hx_pos
      have hp_min := klProjection_isMinOn hAss l_k hx_pos
      obtain ⟨c₀, hc₀_pos, _, hsum₀⟩ := (isMinOn_singleConstraint_weightedKL_iff
        hx_pos hγ (a l_k) (btilde l_k)
        ⟨klProjection hAss l_k (alg5Seq a btilde γ xtilde k), hp_pos, hp_eq⟩
        (posOrthant_subset_nonnegOrthant ι hp_pos)).mp ⟨hp_min, hp_eq⟩
      exact ⟨c₀, hc₀_pos, hsum₀⟩
    have hprimal_k : (fun i ↦
        (∏ l : Fin N, (alg6DualSeq a btilde γ xtilde k l) ^ (a l i / γ i)) * xtilde i) =
        alg5Seq a btilde γ xtilde k :=
      hx_eq
    set c := alg5StepMult a btilde γ l_k (alg5Seq a btilde γ xtilde k)
    have hc_pos : 0 < c := alg5StepMult_pos hex_c
    refine ⟨fun l ↦ ?_, ?_⟩
    · dsimp only [alg6DualSeq]
      rw [hprimal_k]
      split_ifs
      · exact mul_pos hc_pos (hd_pos l)
      · exact hd_pos l
    · ext i
      dsimp only [alg6PrimalSeq, alg6DualSeq, alg5Seq_succ]
      rw [hprimal_k]
      have hprod_split :
          (∏ l : Fin N, (if l = l_k then c * alg6DualSeq a btilde γ xtilde k l
            else alg6DualSeq a btilde γ xtilde k l) ^ (a l i / γ i)) =
          c ^ (a l_k i / γ i) *
            ∏ l : Fin N, (alg6DualSeq a btilde γ xtilde k l) ^ (a l i / γ i) := by
        have hterm : ∀ l ∈ (Finset.univ : Finset (Fin N)),
            (if l = l_k then c * alg6DualSeq a btilde γ xtilde k l
              else alg6DualSeq a btilde γ xtilde k l) ^ (a l i / γ i) =
            (if l = l_k then c ^ (a l i / γ i) else 1) *
              (alg6DualSeq a btilde γ xtilde k l) ^ (a l i / γ i) := by
          intro l _
          split_ifs with hl
          · exact Real.mul_rpow hc_pos.le (hd_pos l).le
          · simp
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq']
        simp
      rw [hprod_split]
      have hki : (∏ l : Fin N, (alg6DualSeq a btilde γ xtilde k l) ^ (a l i / γ i)) * xtilde i =
          alg5Seq a btilde γ xtilde k i :=
        congrFun hx_eq i
      calc c ^ (a l_k i / γ i) *
              (∏ l : Fin N, (alg6DualSeq a btilde γ xtilde k l) ^ (a l i / γ i)) * xtilde i
          = c ^ (a l_k i / γ i) *
              ((∏ l : Fin N, (alg6DualSeq a btilde γ xtilde k l) ^ (a l i / γ i)) * xtilde i) := by
            ring
        _ = c ^ (a l_k i / γ i) * alg5Seq a btilde γ xtilde k i := by rw [hki]

/-- Convergence of **Algorithm 6** (`alg6PrimalSeq`) to the unique constrained minimizer of
`\eqref{eq:opt0}`. -/
theorem tendsto_alg6PrimalSeq_and_isMinOn {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {a : Fin N → ι → ℝ} {btilde : Fin N → ℝ}
    (hex : ∀ l : Fin N, ∃ x₀ ∈ PosOrthant ι, ∑ i : ι, a l i * x₀ i = btilde l)
    {xtilde : ι → ℝ} (hxtilde : xtilde ∈ PosOrthant ι)
    (hfeas : ∃ xbar ∈ NonnegOrthant ι, ∀ l : Fin N, ∑ i : ι, a l i * xbar i = btilde l) :
    ∃ xstar ∈ NonnegOrthant ι,
      Tendsto (alg6PrimalSeq a btilde γ xtilde) atTop (nhds xstar) ∧
      (∀ l : Fin N, ∑ i : ι, a l i * xstar i = btilde l) ∧
      IsMinOn (fun x ↦ weightedKL γ x xtilde)
        (NonnegOrthant ι ∩ {x | ∀ l : Fin N, ∑ i : ι, a l i * x i = btilde l}) xstar := by
  have hseq_eq : alg6PrimalSeq a btilde γ xtilde = alg5Seq a btilde γ xtilde :=
    funext fun k ↦ (alg6PrimalSeq_eq_alg5Seq hγ hex hxtilde k).2
  rw [hseq_eq]
  exact tendsto_alg5Seq_and_isMinOn hγ hex hxtilde hfeas

end Algorithms5And6

/-! ### Algorithms 1 and 2 and Theorem 1 -/

section Algorithms1And2

variable {ι κ : Type*} {N N₁ : ℕ} [NeZero N]

/-- Step multiplier `c_l(k+1) > 0` for **Algorithm 1** (Eqs. `(24)` and `(26)`): solves
`∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * c^{a l p.1 p.2} - b_l * c^{-1/γ_l} = 0` when `l < N₁`, and
`∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * c^{a l p.1 p.2} = btilde l` when `N₁ ≤ l`. -/
noncomputable def alg1StepMult (_hN : N₁ ≤ N) (Z : Finset (ι × κ))
    (a : Fin N → Matrix ι κ ℝ) (btilde γ : Fin N → ℝ)
    (l : Fin N) (T : Matrix ι κ ℝ) (b : Fin N₁ → ℝ) : ℝ := by
  classical
  exact if hlt : l.val < N₁ then
    if h : ∃ c : ℝ, 0 < c ∧
        (∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * c ^ (a l p.1 p.2)) -
          b ⟨l.val, hlt⟩ * c ^ (-1 / γ l) = 0 then
      h.choose
    else 1
  else
    if h : ∃ c : ℝ, 0 < c ∧
        ∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * c ^ (a l p.1 p.2) = btilde l then
      h.choose
    else 1

omit [NeZero N] in
theorem alg1StepMult_def (hN : N₁ ≤ N) (Z : Finset (ι × κ))
    (a : Fin N → Matrix ι κ ℝ) (btilde γ : Fin N → ℝ)
    (l : Fin N) (T : Matrix ι κ ℝ) (b : Fin N₁ → ℝ) :
    alg1StepMult hN Z a btilde γ l T b =
      if hlt : l.val < N₁ then
        @dite _ (∃ c : ℝ, 0 < c ∧
            (∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * c ^ (a l p.1 p.2)) -
              b ⟨l.val, hlt⟩ * c ^ (-1 / γ l) = 0)
          (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 1)
      else
        @dite _ (∃ c : ℝ, 0 < c ∧
            ∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 * c ^ (a l p.1 p.2) = btilde l)
          (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 1) :=
  rfl

/-- **Algorithm 1** (Eqs. `(23)`--`(26)`): cyclic scaling sequence `(T(k), b(k))` initialized at
`T(0) = K|_Z` and `b^l(0) = btilde^l` (`l < N₁`). -/
noncomputable def alg1Seq (hN : N₁ ≤ N) (Z : Finset (ι × κ)) (K : Matrix ι κ ℝ)
    (a : Fin N → Matrix ι κ ℝ) (btilde γ : Fin N → ℝ) :
    ℕ → Matrix ι κ ℝ × (Fin N₁ → ℝ)
  | 0 => by
    classical
    exact (Matrix.of fun i j ↦ if (i, j) ∈ Z then K i j else 0,
      fun l ↦ btilde (Fin.castLE hN l))
  | k + 1 => by
    classical
    let l_k : Fin N := ⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩
    let prev := alg1Seq hN Z K a btilde γ k
    let c := alg1StepMult hN Z a btilde γ l_k prev.1 prev.2
    exact (Matrix.of fun i j ↦ if (i, j) ∈ Z then c ^ (a l_k i j) * prev.1 i j else 0,
      fun m : Fin N₁ ↦
        if l_k.val = m.val then c ^ (-1 / γ (Fin.castLE hN m)) * prev.2 m else prev.2 m)

@[simp]
theorem alg1Seq_zero [DecidableEq ι] [DecidableEq κ] (hN : N₁ ≤ N) (Z : Finset (ι × κ))
    (K : Matrix ι κ ℝ) (a : Fin N → Matrix ι κ ℝ) (btilde γ : Fin N → ℝ) :
    alg1Seq hN Z K a btilde γ 0 =
      (Matrix.of fun i j ↦ if (i, j) ∈ Z then K i j else 0,
        fun l ↦ btilde (Fin.castLE hN l)) := by
  classical
  dsimp only [alg1Seq]
  congr 1
  ext i j
  simp

@[simp]
theorem alg1Seq_succ [DecidableEq ι] [DecidableEq κ] (hN : N₁ ≤ N) (Z : Finset (ι × κ))
    (K : Matrix ι κ ℝ) (a : Fin N → Matrix ι κ ℝ) (btilde γ : Fin N → ℝ) (k : ℕ) :
    alg1Seq hN Z K a btilde γ (k + 1) =
      let l_k : Fin N := ⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩
      let prev := alg1Seq hN Z K a btilde γ k
      let c := alg1StepMult hN Z a btilde γ l_k prev.1 prev.2
      (Matrix.of fun i j ↦ if (i, j) ∈ Z then c ^ (a l_k i j) * prev.1 i j else 0,
        fun m : Fin N₁ ↦
          if l_k.val = m.val then c ^ (-1 / γ (Fin.castLE hN m)) * prev.2 m else prev.2 m) := by
  classical
  dsimp only [alg1Seq]
  congr 1
  ext i j
  simp

private noncomputable def slackEmbed {Z : Finset (ι × κ)}
    (q : Matrix ι κ ℝ × (Fin N₁ → ℝ)) : {p // p ∈ Z} ⊕ Fin N₁ → ℝ :=
  Sum.elim (fun p : Z ↦ q.1 p.1.1 p.1.2) q.2

private noncomputable def slackA (Z : Finset (ι × κ)) (N N₁ : ℕ)
    (a : Fin N → Matrix ι κ ℝ) (l : Fin N) : {p // p ∈ Z} ⊕ Fin N₁ → ℝ :=
  Sum.elim (fun p : Z ↦ a l p.1.1 p.1.2) (fun m : Fin N₁ ↦ if l.val = m.val then -1 else 0)

private def slackB (btilde : Fin N → ℝ) (N₁ : ℕ) (l : Fin N) : ℝ :=
  if l.val < N₁ then 0 else btilde l

private noncomputable def slackGamma (Z : Finset (ι × κ)) (hN : N₁ ≤ N) (γ : Fin N → ℝ) :
    {p // p ∈ Z} ⊕ Fin N₁ → ℝ :=
  Sum.elim (fun _ : Z ↦ 1) (fun l ↦ γ (Fin.castLE hN l))

omit [NeZero N] in
private lemma slack_sum_formula (hN : N₁ ≤ N) (Z : Finset (ι × κ))
    (a : Fin N → Matrix ι κ ℝ) (γ : Fin N → ℝ) (l : Fin N)
    (q : Matrix ι κ ℝ × (Fin N₁ → ℝ)) (c : ℝ) :
    (∑ w : {p // p ∈ Z} ⊕ Fin N₁,
        slackA Z N N₁ a l w * slackEmbed q w * c ^ (slackA Z N N₁ a l w / slackGamma Z hN γ w)) =
      if hlt : l.val < N₁ then
        (∑ p ∈ Z, a l p.1 p.2 * q.1 p.1 p.2 * c ^ (a l p.1 p.2)) -
          q.2 ⟨l.val, hlt⟩ * c ^ (-1 / γ l)
      else
        ∑ p ∈ Z, a l p.1 p.2 * q.1 p.1 p.2 * c ^ (a l p.1 p.2) := by
  classical
  rw [Fintype.sum_sum_type]
  have hZ : ∑ p : Z,
      slackA Z N N₁ a l (Sum.inl p) * slackEmbed q (Sum.inl p) *
        c ^ (slackA Z N N₁ a l (Sum.inl p) / slackGamma Z hN γ (Sum.inl p)) =
      ∑ p ∈ Z, a l p.1 p.2 * q.1 p.1 p.2 * c ^ (a l p.1 p.2) := by
    rw [← Finset.sum_attach Z]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [slackA, slackEmbed, slackGamma]
  rw [hZ]
  by_cases hlt : l.val < N₁
  · simp only [dite_eq_left hlt]
    have hsingle : ∑ m : Fin N₁,
        slackA Z N N₁ a l (Sum.inr m) * slackEmbed (Z := Z) q (Sum.inr m) *
          c ^ (slackA Z N N₁ a l (Sum.inr m) / slackGamma Z hN γ (Sum.inr m)) =
        -(q.2 ⟨l.val, hlt⟩ * c ^ (-1 / γ l)) := by
      have hsplit : ∀ m ∈ (Finset.univ : Finset (Fin N₁)),
          slackA Z N N₁ a l (Sum.inr m) * slackEmbed (Z := Z) q (Sum.inr m) *
            c ^ (slackA Z N N₁ a l (Sum.inr m) / slackGamma Z hN γ (Sum.inr m)) =
          if m = ⟨l.val, hlt⟩ then -(q.2 ⟨l.val, hlt⟩ * c ^ (-1 / γ l)) else 0 := by
        intro m _
        by_cases hm : m = ⟨l.val, hlt⟩
        · subst hm
          have hcast : Fin.castLE hN ⟨l.val, hlt⟩ = l := Fin.ext rfl
          simp [slackA, slackEmbed, slackGamma, hcast]
        · have hne : l.val ≠ m.val := fun h ↦ hm (Fin.ext h.symm)
          simp [slackA, hm, ite_eq_right hne]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_eq']
      simp
    rw [hsingle, sub_eq_add_neg]
  · simp only [dite_eq_right hlt]
    have hzero : ∑ m : Fin N₁,
        slackA Z N N₁ a l (Sum.inr m) * slackEmbed (Z := Z) q (Sum.inr m) *
          c ^ (slackA Z N N₁ a l (Sum.inr m) / slackGamma Z hN γ (Sum.inr m)) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hne : l.val ≠ m.val := fun h ↦ hlt (h ▸ m.isLt)
      simp [slackA, ite_eq_right hne]
    rw [hzero, add_zero]

omit [NeZero N] in
private lemma alg1StepMult_eq_alg5StepMult (hN : N₁ ≤ N) (Z : Finset (ι × κ))
    (a : Fin N → Matrix ι κ ℝ) (btilde γ : Fin N → ℝ)
    (l : Fin N) (q : Matrix ι κ ℝ × (Fin N₁ → ℝ)) :
    alg1StepMult hN Z a btilde γ l q.1 q.2 =
      alg5StepMult (slackA Z N N₁ a) (slackB btilde N₁) (slackGamma Z hN γ) l (slackEmbed q) := by
  classical
  dsimp only [alg1StepMult, alg5StepMult, slackB]
  by_cases hlt : l.val < N₁
  · simp only [dite_eq_left hlt, ite_eq_left hlt]
    have hpred : (fun c : ℝ ↦ 0 < c ∧
        (∑ p ∈ Z, a l p.1 p.2 * q.1 p.1 p.2 * c ^ (a l p.1 p.2)) -
          q.2 ⟨l.val, hlt⟩ * c ^ (-1 / γ l) = 0) =
        (fun c : ℝ ↦ 0 < c ∧
          ∑ i, slackA Z N N₁ a l i * slackEmbed q i *
            c ^ (slackA Z N N₁ a l i / slackGamma Z hN γ i) = 0) := by
      funext c
      refine propext (and_congr_right fun _ ↦ ?_)
      rw [slack_sum_formula hN Z a γ l q c]
      simp only [dite_eq_left hlt]
    simp only [hpred]
  · simp only [dite_eq_right hlt, ite_eq_right hlt]
    have hpred : (fun c : ℝ ↦ 0 < c ∧
        ∑ p ∈ Z, a l p.1 p.2 * q.1 p.1 p.2 * c ^ (a l p.1 p.2) = btilde l) =
        (fun c : ℝ ↦ 0 < c ∧
          ∑ i, slackA Z N N₁ a l i * slackEmbed q i *
            c ^ (slackA Z N N₁ a l i / slackGamma Z hN γ i) = btilde l) := by
      funext c
      refine propext (and_congr_right fun _ ↦ ?_)
      rw [slack_sum_formula hN Z a γ l q c]
      simp only [dite_eq_right hlt]
    simp only [hpred]

private lemma alg1Seq_embed_eq_alg5Seq (hN : N₁ ≤ N) (Z : Finset (ι × κ))
    (K : Matrix ι κ ℝ) (a : Fin N → Matrix ι κ ℝ) (btilde γ : Fin N → ℝ) (k : ℕ) :
    slackEmbed (alg1Seq hN Z K a btilde γ k) =
      alg5Seq (slackA Z N N₁ a) (slackB btilde N₁) (slackGamma Z hN γ)
        (slackEmbed (alg1Seq hN Z K a btilde γ 0)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext w
    let l_k : Fin N := ⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩
    have h1 : ∀ p ∈ Z, (alg1Seq hN Z K a btilde γ (k + 1)).1 p.1 p.2 =
        (alg1StepMult hN Z a btilde γ l_k
          (alg1Seq hN Z K a btilde γ k).1 (alg1Seq hN Z K a btilde γ k).2) ^ (a l_k p.1 p.2) *
          (alg1Seq hN Z K a btilde γ k).1 p.1 p.2 := by
      intro p hp
      simp [alg1Seq, hp, l_k]
    have h2 : (alg1Seq hN Z K a btilde γ (k + 1)).2 =
        fun m : Fin N₁ ↦
          if l_k.val = m.val then
            (alg1StepMult hN Z a btilde γ l_k
              (alg1Seq hN Z K a btilde γ k).1 (alg1Seq hN Z K a btilde γ k).2) ^
              (-1 / γ (Fin.castLE hN m)) *
              (alg1Seq hN Z K a btilde γ k).2 m
          else (alg1Seq hN Z K a btilde γ k).2 m := rfl
    rcases w with p | m
    · calc slackEmbed (alg1Seq hN Z K a btilde γ (k + 1)) (Sum.inl p)
          = (alg1Seq hN Z K a btilde γ (k + 1)).1 p.1.1 p.1.2 := rfl
        _ = (alg1StepMult hN Z a btilde γ l_k
              (alg1Seq hN Z K a btilde γ k).1 (alg1Seq hN Z K a btilde γ k).2) ^
              (a l_k p.1.1 p.1.2) *
              (alg1Seq hN Z K a btilde γ k).1 p.1.1 p.1.2 := h1 p.1 p.2
        _ = (alg1StepMult hN Z a btilde γ l_k
              (alg1Seq hN Z K a btilde γ k).1 (alg1Seq hN Z K a btilde γ k).2) ^
              (a l_k p.1.1 p.1.2) *
              slackEmbed (alg1Seq hN Z K a btilde γ k) (Sum.inl p) := rfl
        _ = (alg5StepMult (slackA Z N N₁ a) (slackB btilde N₁) (slackGamma Z hN γ) l_k
              (alg5Seq (slackA Z N N₁ a) (slackB btilde N₁) (slackGamma Z hN γ)
                (slackEmbed (alg1Seq hN Z K a btilde γ 0)) k)) ^
              (slackA Z N N₁ a l_k (Sum.inl p) / slackGamma Z hN γ (Sum.inl p)) *
              alg5Seq (slackA Z N N₁ a) (slackB btilde N₁) (slackGamma Z hN γ)
                (slackEmbed (alg1Seq hN Z K a btilde γ 0)) k (Sum.inl p) := by
            rw [alg1StepMult_eq_alg5StepMult, ih]
            simp [slackA, slackGamma]
        _ = alg5Seq (slackA Z N N₁ a) (slackB btilde N₁) (slackGamma Z hN γ)
              (slackEmbed (alg1Seq hN Z K a btilde γ 0)) (k + 1) (Sum.inl p) :=
            (congrFun (alg5Seq_succ _ _ _ _ k) (Sum.inl p)).symm
    · calc slackEmbed (alg1Seq hN Z K a btilde γ (k + 1)) (Sum.inr m)
          = if l_k.val = m.val then
              (alg1StepMult hN Z a btilde γ l_k
                (alg1Seq hN Z K a btilde γ k).1 (alg1Seq hN Z K a btilde γ k).2) ^
                (-1 / γ (Fin.castLE hN m)) *
                slackEmbed (alg1Seq hN Z K a btilde γ k) (Sum.inr m)
            else slackEmbed (alg1Seq hN Z K a btilde γ k) (Sum.inr m) := congrFun h2 m
        _ = (alg5StepMult (slackA Z N N₁ a) (slackB btilde N₁) (slackGamma Z hN γ) l_k
              (alg5Seq (slackA Z N N₁ a) (slackB btilde N₁) (slackGamma Z hN γ)
                (slackEmbed (alg1Seq hN Z K a btilde γ 0)) k)) ^
              (slackA Z N N₁ a l_k (Sum.inr m) / slackGamma Z hN γ (Sum.inr m)) *
              alg5Seq (slackA Z N N₁ a) (slackB btilde N₁) (slackGamma Z hN γ)
                (slackEmbed (alg1Seq hN Z K a btilde γ 0)) k (Sum.inr m) := by
            rw [alg1StepMult_eq_alg5StepMult, ih]
            dsimp only [slackA, slackGamma, Sum.elim_inr]
            by_cases hm : l_k.val = m.val
            · have hcast : Fin.castLE hN m = l_k := Fin.ext hm.symm
              simp [hm, hcast]
            · simp [hm]
        _ = alg5Seq (slackA Z N N₁ a) (slackB btilde N₁) (slackGamma Z hN γ)
              (slackEmbed (alg1Seq hN Z K a btilde γ 0)) (k + 1) (Sum.inr m) :=
            (congrFun (alg5Seq_succ _ _ _ _ k) (Sum.inr m)).symm

omit [NeZero N] in
private lemma slack_single_int_feas (hN : N₁ ≤ N)
    {Z : Finset (ι × κ)} {K : Matrix ι κ ℝ} (hK : ∀ p ∈ Z, 0 < K p.1 p.2)
    {a : Fin N → Matrix ι κ ℝ} {btilde γ : Fin N → ℝ}
    (ha_nonneg : ∀ l : Fin N₁, ∀ p ∈ Z, 0 ≤ a (Fin.castLE hN l) p.1 p.2)
    (ha_pos : ∀ l : Fin N₁, ∃ p ∈ Z, 0 < a (Fin.castLE hN l) p.1 p.2)
    (hint_hard : ∀ l : Fin N, N₁ ≤ l.val →
      ∃ T_l ∈ PosSupportPlans Z, ∑ p ∈ Z, a l p.1 p.2 * T_l p.1 p.2 = btilde l) :
    ∀ l : Fin N, ∃ v₀ ∈ PosOrthant ({p // p ∈ Z} ⊕ Fin N₁),
      ∑ w : {p // p ∈ Z} ⊕ Fin N₁, slackA Z N N₁ a l w * v₀ w = slackB btilde N₁ l := by
  classical
  intro l
  by_cases hlt : l.val < N₁
  · let l₁ : Fin N₁ := ⟨l.val, hlt⟩
    have hcast : Fin.castLE hN l₁ = l := Fin.ext rfl
    let b_val : ℝ := ∑ p ∈ Z, a l p.1 p.2 * K p.1 p.2
    have hb_pos : 0 < b_val := by
      obtain ⟨p₀, hp₀Z, ha₀⟩ := ha_pos l₁
      rw [hcast] at ha₀
      refine Finset.sum_pos' (fun p hp ↦ ?_) ⟨p₀, hp₀Z, mul_pos ha₀ (hK p₀ hp₀Z)⟩
      have hnn := ha_nonneg l₁ p hp
      rw [hcast] at hnn
      exact mul_nonneg hnn (hK p hp).le
    let q₀ : Matrix ι κ ℝ × (Fin N₁ → ℝ) := (K, fun _ ↦ b_val)
    refine ⟨slackEmbed q₀, ?_, ?_⟩
    · rintro (p | m)
      · exact hK p.1 p.2
      · exact hb_pos
    · have h1 := slack_sum_formula hN Z a γ l q₀ 1
      simp only [Real.one_rpow, mul_one, dite_eq_left hlt] at h1
      rw [h1]
      dsimp [slackB]
      simp only [ite_eq_left hlt]
      exact sub_self _
  · obtain ⟨T_l, hTl_pos, hTl_eq⟩ := hint_hard l (not_lt.mp hlt)
    let q₀ : Matrix ι κ ℝ × (Fin N₁ → ℝ) := (T_l, fun _ ↦ 1)
    refine ⟨slackEmbed q₀, ?_, ?_⟩
    · rintro (p | m)
      · exact hTl_pos.1 p.1 p.2
      · exact zero_lt_one
    · have h1 := slack_sum_formula hN Z a γ l q₀ 1
      simp only [Real.one_rpow, mul_one, dite_eq_right hlt] at h1
      rw [h1]
      dsimp [slackB]
      simp only [ite_eq_right hlt]
      exact hTl_eq

/-- **Theorem 1** and **Subsection 5.1**: under joint
feasibility of `\eqref{eq:GenOpt2}` and single-constraint interior feasibility on `Z`, the
sequence `{T(k), b(k)}` generated by Algorithm 1 converges to `(Tstar, bstar)` where `Tstar` is
the unique minimizer of `genOTObj Z K a btilde γ N₁` over `GenOTFeasibleSet Z a btilde N₁`. -/
theorem tendsto_alg1Seq_and_isMinOn (hN : N₁ ≤ N)
    {Z : Finset (ι × κ)} {K : Matrix ι κ ℝ} (hK : ∀ p ∈ Z, 0 < K p.1 p.2)
    {a : Fin N → Matrix ι κ ℝ} {btilde γ : Fin N → ℝ}
    (ha_nonneg : ∀ l : Fin N₁, ∀ p ∈ Z, 0 ≤ a (Fin.castLE hN l) p.1 p.2)
    (ha_pos : ∀ l : Fin N₁, ∃ p ∈ Z, 0 < a (Fin.castLE hN l) p.1 p.2)
    (hbtilde_pos : ∀ l : Fin N₁, 0 < btilde (Fin.castLE hN l))
    (hγ_pos : ∀ l : Fin N₁, 0 < γ (Fin.castLE hN l))
    (hint_hard : ∀ l : Fin N, N₁ ≤ l.val →
      ∃ T_l ∈ PosSupportPlans Z, ∑ p ∈ Z, a l p.1 p.2 * T_l p.1 p.2 = btilde l)
    (hfeas : (GenOTFeasibleSet Z a btilde N₁).Nonempty) :
    ∃ (Tstar : Matrix ι κ ℝ) (bstar : Fin N₁ → ℝ),
      Tstar ∈ GenOTFeasibleSet Z a btilde N₁ ∧
      (∀ i j, Tendsto (fun k ↦ (alg1Seq hN Z K a btilde γ k).1 i j) atTop (nhds (Tstar i j))) ∧
      Tendsto (fun k ↦ (alg1Seq hN Z K a btilde γ k).2) atTop (nhds bstar) ∧
      IsMinOn (genOTObj Z K a btilde γ N₁) (GenOTFeasibleSet Z a btilde N₁) Tstar := by
  classical
  let V := {p // p ∈ Z} ⊕ Fin N₁
  let proj : (V → ℝ) → Matrix ι κ ℝ × (Fin N₁ → ℝ) := fun v ↦
    (Matrix.of fun i j ↦ if h : (i, j) ∈ Z then v (Sum.inl ⟨(i, j), h⟩) else 0,
     fun l ↦ v (Sum.inr l))
  let xtilde : V → ℝ := slackEmbed (alg1Seq hN Z K a btilde γ 0)
  have hxtilde_pos : xtilde ∈ PosOrthant V := by
    rintro (p | l)
    · simpa [xtilde, slackEmbed, alg1Seq] using hK p.1 p.2
    · exact hbtilde_pos l
  have hγ_vec_pos : ∀ v : V, 0 < slackGamma Z hN γ v := by
    rintro (p | l)
    · exact zero_lt_one
    · exact hγ_pos l
  have hex_V := slack_single_int_feas hN hK ha_nonneg ha_pos hint_hard (γ := γ)
  have hfeas_V : ∃ vbar ∈ NonnegOrthant V,
      ∀ l : Fin N, ∑ w : V, slackA Z N N₁ a l w * vbar w = slackB btilde N₁ l := by
    obtain ⟨Tbar, hTbar_allow, hTbar_const⟩ := hfeas
    let bbar : Fin N₁ → ℝ := fun l ↦ ∑ p ∈ Z, a (Fin.castLE hN l) p.1 p.2 * Tbar p.1 p.2
    refine ⟨slackEmbed (Tbar, bbar), ?_, ?_⟩
    · rintro (p | l)
      · exact hTbar_allow.1 p.1.1 p.1.2
      · exact Finset.sum_nonneg fun p hp ↦ mul_nonneg (ha_nonneg l p hp) (hTbar_allow.1 p.1 p.2)
    · intro l
      have h1 := slack_sum_formula hN Z a γ l (Tbar, bbar) 1
      simp only [Real.one_rpow, mul_one] at h1
      rw [h1]
      dsimp [slackB]
      by_cases hlt : l.val < N₁
      · simp only [dite_eq_left hlt, ite_eq_left hlt]
        dsimp [bbar]
        exact sub_self _
      · simp only [dite_eq_right hlt, ite_eq_right hlt]
        exact hTbar_const l (not_lt.mp hlt)
  obtain ⟨vstar, hvstar_nonneg, hvstar_lim, hvstar_eq, hvstar_min⟩ :=
    tendsto_alg5Seq_and_isMinOn hγ_vec_pos hex_V hxtilde_pos hfeas_V
  let qstar := proj vstar
  have hemb_qstar : slackEmbed qstar = vstar := by
    ext x; cases x <;> simp [qstar, slackEmbed, proj]
  refine ⟨qstar.1, qstar.2, ⟨⟨fun i j ↦ ?_, fun i j hij ↦ by simp [qstar, proj, hij]⟩,
      fun l hl ↦ ?_⟩, fun i j ↦ ?_, ?_, ?_⟩
  · dsimp [qstar, proj]; split_ifs with h
    · exact hvstar_nonneg (Sum.inl ⟨(i, j), h⟩)
    · exact le_rfl
  · have h1 := hvstar_eq l
    have h2 := slack_sum_formula hN Z a γ l qstar 1
    simp only [Real.one_rpow, mul_one, dite_eq_right (not_lt.mpr hl)] at h2
    rw [hemb_qstar] at h2
    rw [h2] at h1
    dsimp [slackB] at h1
    simp only [ite_eq_right (not_lt.mpr hl)] at h1
    exact h1
  · by_cases hij : (i, j) ∈ Z
    · have hcoord := (tendsto_pi_nhds.mp hvstar_lim) (Sum.inl ⟨(i, j), hij⟩)
      have heq : (fun k ↦ (alg1Seq hN Z K a btilde γ k).1 i j) =
          fun k ↦ alg5Seq (slackA Z N N₁ a) (slackB btilde N₁) (slackGamma Z hN γ) xtilde k
            (Sum.inl ⟨(i, j), hij⟩) := by
        ext k
        exact congrFun (alg1Seq_embed_eq_alg5Seq hN Z K a btilde γ k) (Sum.inl ⟨(i, j), hij⟩)
      rw [heq]
      simpa [qstar, proj, hij] using hcoord
    · have heq : (fun k ↦ (alg1Seq hN Z K a btilde γ k).1 i j) = fun _ ↦ 0 := by
        ext k; cases k <;> simp [alg1Seq, hij]
      rw [heq]
      simp [qstar, proj, hij]
  · rw [tendsto_pi_nhds]
    intro l
    have hcoord := (tendsto_pi_nhds.mp hvstar_lim) (Sum.inr l)
    have heq : (fun k ↦ (alg1Seq hN Z K a btilde γ k).2 l) =
        fun k ↦ alg5Seq (slackA Z N N₁ a) (slackB btilde N₁) (slackGamma Z hN γ) xtilde k
          (Sum.inr l) := by
      ext k
      exact congrFun (alg1Seq_embed_eq_alg5Seq hN Z K a btilde γ k) (Sum.inr l)
    rw [heq]
    exact hcoord
  · have hweighted_eq : ∀ q : Matrix ι κ ℝ × (Fin N₁ → ℝ),
        weightedKL (slackGamma Z hN γ) (slackEmbed q) xtilde =
          genOTSlackObj Z K btilde γ hN q.1 q.2 := by
      intro q
      rw [weightedKL_def, Fintype.sum_sum_type, genOTSlackObj_def, matrixKL_def]
      congr 1
      rw [← Finset.sum_attach Z]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [slackGamma, slackEmbed, xtilde, alg1Seq]
    have hqstar_slack : IsMinOn (fun q ↦ genOTSlackObj Z K btilde γ hN q.1 q.2)
        (GenOTSlackFeasibleSet Z a btilde hN) qstar := by
      intro q hq
      have hv_q : slackEmbed q ∈ NonnegOrthant V ∩
          {v | ∀ l : Fin N, ∑ w : V, slackA Z N N₁ a l w * v w = slackB btilde N₁ l} := by
        refine ⟨?_, fun l ↦ ?_⟩
        · rintro (p | l)
          · exact hq.1.1 p.1.1 p.1.2
          · exact hq.2.1 l
        · have hf := slack_sum_formula hN Z a γ l q 1
          simp only [Real.one_rpow, mul_one] at hf
          rw [hf]
          dsimp [slackB]
          by_cases hlt : l.val < N₁
          · simp only [dite_eq_left hlt, ite_eq_left hlt]
            exact hq.2.2.1 ⟨l.val, hlt⟩
          · simp only [dite_eq_right hlt, ite_eq_right hlt]
            exact hq.2.2.2 l (not_lt.mp hlt)
      calc genOTSlackObj Z K btilde γ hN qstar.1 qstar.2
          = weightedKL (slackGamma Z hN γ) vstar xtilde := by
            rw [← hemb_qstar]
            exact (hweighted_eq qstar).symm
        _ ≤ weightedKL (slackGamma Z hN γ) (slackEmbed q) xtilde := hvstar_min hv_q
        _ = genOTSlackObj Z K btilde γ hN q.1 q.2 := hweighted_eq q
    have hqstar_b : qstar.2 = fun l : Fin N₁ ↦
        ∑ p ∈ Z, a (Fin.castLE hN l) p.1 p.2 * qstar.1 p.1 p.2 := by
      ext l
      have h1 := hvstar_eq (Fin.castLE hN l)
      have h2 := slack_sum_formula hN Z a γ (Fin.castLE hN l) qstar 1
      simp only [Real.one_rpow, mul_one, Fin.val_castLE, dite_eq_left l.isLt] at h2
      rw [hemb_qstar] at h2
      rw [h2] at h1
      dsimp [slackB] at h1
      simp only [ite_eq_left l.isLt] at h1
      exact (sub_eq_zero.mp h1).symm
    have hqstar_pair : qstar = (qstar.1, fun l : Fin N₁ ↦
        ∑ p ∈ Z, a (Fin.castLE hN l) p.1 p.2 * qstar.1 p.1 p.2) :=
      Prod.ext rfl hqstar_b
    rw [hqstar_pair] at hqstar_slack
    exact (isMinOn_genOTObj_iff_slack hN ha_nonneg qstar.1).mpr hqstar_slack

/-- Cumulative dual scaling variables `d_l(k)` for **Algorithm 2** (Eqs. `(27)`--`(30)`). -/
noncomputable def alg2DualSeq (hN : N₁ ≤ N) (Z : Finset (ι × κ)) (K : Matrix ι κ ℝ)
    (a : Fin N → Matrix ι κ ℝ) (btilde γ : Fin N → ℝ) : ℕ → (Fin N → ℝ)
  | 0 => fun _ ↦ 1
  | k + 1 =>
    let l_k : Fin N := ⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩
    let prev := alg1Seq hN Z K a btilde γ k
    let c := alg1StepMult hN Z a btilde γ l_k prev.1 prev.2
    fun l ↦
      if l = l_k then c * alg2DualSeq hN Z K a btilde γ k l else alg2DualSeq hN Z K a btilde γ k l

/-- Primal transport plan sequence `T(k)` generated by **Algorithm 2** (Eq. `(30)`):
`T(k)_{ij} = (∏_{l=1}^N d_l(k)^{a^l_{ij}}) K_{ij}` for `(i, j) ∈ Z` and `0` otherwise. -/
noncomputable def alg2PlanSeq (hN : N₁ ≤ N) (Z : Finset (ι × κ)) (K : Matrix ι κ ℝ)
    (a : Fin N → Matrix ι κ ℝ) (btilde γ : Fin N → ℝ) (k : ℕ) : Matrix ι κ ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if (i, j) ∈ Z then (∏ l : Fin N, (alg2DualSeq hN Z K a btilde γ k l) ^ (a l i j)) * K i j
    else 0

/-- Exact equivalence between **Algorithm 2** and **Algorithm 1**: `alg2PlanSeq` coincides with
`(alg1Seq ...).1` at every iteration `k`. -/
theorem alg2PlanSeq_eq_alg1Seq (hN : N₁ ≤ N)
    {Z : Finset (ι × κ)} {K : Matrix ι κ ℝ} (hK : ∀ p ∈ Z, 0 < K p.1 p.2)
    {a : Fin N → Matrix ι κ ℝ} {btilde γ : Fin N → ℝ}
    (ha_nonneg : ∀ l : Fin N₁, ∀ p ∈ Z, 0 ≤ a (Fin.castLE hN l) p.1 p.2)
    (ha_pos : ∀ l : Fin N₁, ∃ p ∈ Z, 0 < a (Fin.castLE hN l) p.1 p.2)
    (hbtilde_pos : ∀ l : Fin N₁, 0 < btilde (Fin.castLE hN l))
    (hγ_pos : ∀ l : Fin N₁, 0 < γ (Fin.castLE hN l))
    (hint_hard : ∀ l : Fin N, N₁ ≤ l.val →
      ∃ T_l ∈ PosSupportPlans Z, ∑ p ∈ Z, a l p.1 p.2 * T_l p.1 p.2 = btilde l) :
    ∀ k : ℕ, (∀ l : Fin N, 0 < alg2DualSeq hN Z K a btilde γ k l) ∧
      alg2PlanSeq hN Z K a btilde γ k = (alg1Seq hN Z K a btilde γ k).1 := by
  classical
  let V := {p // p ∈ Z} ⊕ Fin N₁
  let xtilde : V → ℝ := slackEmbed (alg1Seq hN Z K a btilde γ 0)
  have hxtilde_pos : xtilde ∈ PosOrthant V := by
    rintro (p | l)
    · simpa [xtilde, slackEmbed, alg1Seq] using hK p.1 p.2
    · exact hbtilde_pos l
  have hγ_vec_pos : ∀ v : V, 0 < slackGamma Z hN γ v := by
    rintro (p | l)
    · exact zero_lt_one
    · exact hγ_pos l
  have hex_V := slack_single_int_feas hN hK ha_nonneg ha_pos hint_hard (γ := γ)
  let hAss := hasInteriorKLProjections_of_exists_pos hγ_vec_pos hex_V
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ ↦ zero_lt_one, ?_⟩
    ext i j
    dsimp only [alg2PlanSeq, alg2DualSeq, alg1Seq, Matrix.of_apply]
    split_ifs <;> simp
  | succ k ih =>
    obtain ⟨hd_pos, hT_eq⟩ := ih
    let l_k : Fin N := ⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩
    have hx_pos : alg5Seq (slackA Z N N₁ a) (slackB btilde N₁) (slackGamma Z hN γ) xtilde k ∈
        PosOrthant V := by
      rw [alg5Seq_eq_cyclicKLSeq hγ_vec_pos hex_V hxtilde_pos k]
      exact cyclicKLSeq_mem_posOrthant hAss hxtilde_pos k
    have hex_c5 : ∃ c : ℝ, 0 < c ∧
        ∑ u : V, slackA Z N N₁ a l_k u *
          alg5Seq (slackA Z N N₁ a) (slackB btilde N₁) (slackGamma Z hN γ) xtilde k u *
          c ^ (slackA Z N N₁ a l_k u / slackGamma Z hN γ u) = slackB btilde N₁ l_k := by
      have hp_pos := klProjection_mem_posOrthant hAss l_k hx_pos
      have hp_eq := klProjection_eq hAss l_k hx_pos
      have hp_min := klProjection_isMinOn hAss l_k hx_pos
      obtain ⟨c₀, hc₀_pos, _, hsum₀⟩ := (isMinOn_singleConstraint_weightedKL_iff
        hx_pos hγ_vec_pos (slackA Z N N₁ a l_k) (slackB btilde N₁ l_k)
        ⟨klProjection hAss l_k
          (alg5Seq (slackA Z N N₁ a) (slackB btilde N₁) (slackGamma Z hN γ) xtilde k),
          hp_pos, hp_eq⟩
        (posOrthant_subset_nonnegOrthant V hp_pos)).mp ⟨hp_min, hp_eq⟩
      exact ⟨c₀, hc₀_pos, hsum₀⟩
    set c := alg1StepMult hN Z a btilde γ l_k
      (alg1Seq hN Z K a btilde γ k).1 (alg1Seq hN Z K a btilde γ k).2
    have hc_pos : 0 < c := by
      dsimp only [c]
      rw [alg1StepMult_eq_alg5StepMult, alg1Seq_embed_eq_alg5Seq]
      exact alg5StepMult_pos hex_c5
    refine ⟨fun l ↦ ?_, ?_⟩
    · dsimp only [alg2DualSeq]
      split_ifs
      · exact mul_pos hc_pos (hd_pos l)
      · exact hd_pos l
    · ext i j
      dsimp only [alg2PlanSeq, alg2DualSeq, alg1Seq, Matrix.of_apply]
      by_cases hij : (i, j) ∈ Z
      · simp only [ite_eq_left hij]
        have hprod_split :
            (∏ l : Fin N, (if l = l_k then c * alg2DualSeq hN Z K a btilde γ k l
              else alg2DualSeq hN Z K a btilde γ k l) ^ (a l i j)) =
            c ^ (a l_k i j) *
              ∏ l : Fin N, (alg2DualSeq hN Z K a btilde γ k l) ^ (a l i j) := by
          have hterm : ∀ l ∈ (Finset.univ : Finset (Fin N)),
              (if l = l_k then c * alg2DualSeq hN Z K a btilde γ k l
                else alg2DualSeq hN Z K a btilde γ k l) ^ (a l i j) =
              (if l = l_k then c ^ (a l i j) else 1) *
                (alg2DualSeq hN Z K a btilde γ k l) ^ (a l i j) := by
            intro l _
            split_ifs with hl
            · exact Real.mul_rpow hc_pos.le (hd_pos l).le
            · simp
          rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq']
          simp
        rw [hprod_split]
        have hprev_ij : (∏ l : Fin N, (alg2DualSeq hN Z K a btilde γ k l) ^ (a l i j)) * K i j =
            (alg1Seq hN Z K a btilde γ k).1 i j := by
          have h1 := congrFun (congrFun hT_eq i) j
          simpa [alg2PlanSeq, hij] using h1
        calc c ^ (a l_k i j) *
                (∏ l : Fin N, (alg2DualSeq hN Z K a btilde γ k l) ^ (a l i j)) * K i j
            = c ^ (a l_k i j) *
                ((∏ l : Fin N, (alg2DualSeq hN Z K a btilde γ k l) ^ (a l i j)) * K i j) := by
              ring
          _ = c ^ (a l_k i j) * (alg1Seq hN Z K a btilde γ k).1 i j := by rw [hprev_ij]
      · simp only [ite_eq_right hij]

/-- Convergence of **Algorithm 2** (`alg2PlanSeq`) to the unique minimizer of
`\eqref{eq:GenOpt2}`. -/
theorem tendsto_alg2PlanSeq_and_isMinOn (hN : N₁ ≤ N)
    {Z : Finset (ι × κ)} {K : Matrix ι κ ℝ} (hK : ∀ p ∈ Z, 0 < K p.1 p.2)
    {a : Fin N → Matrix ι κ ℝ} {btilde γ : Fin N → ℝ}
    (ha_nonneg : ∀ l : Fin N₁, ∀ p ∈ Z, 0 ≤ a (Fin.castLE hN l) p.1 p.2)
    (ha_pos : ∀ l : Fin N₁, ∃ p ∈ Z, 0 < a (Fin.castLE hN l) p.1 p.2)
    (hbtilde_pos : ∀ l : Fin N₁, 0 < btilde (Fin.castLE hN l))
    (hγ_pos : ∀ l : Fin N₁, 0 < γ (Fin.castLE hN l))
    (hint_hard : ∀ l : Fin N, N₁ ≤ l.val →
      ∃ T_l ∈ PosSupportPlans Z, ∑ p ∈ Z, a l p.1 p.2 * T_l p.1 p.2 = btilde l)
    (hfeas : (GenOTFeasibleSet Z a btilde N₁).Nonempty) :
    ∃ Tstar ∈ GenOTFeasibleSet Z a btilde N₁,
      (∀ i j, Tendsto (fun k ↦ alg2PlanSeq hN Z K a btilde γ k i j) atTop (nhds (Tstar i j))) ∧
      IsMinOn (genOTObj Z K a btilde γ N₁) (GenOTFeasibleSet Z a btilde N₁) Tstar := by
  obtain ⟨Tstar, _, hTstar_mem, hT_lim, _, hTstar_min⟩ :=
    tendsto_alg1Seq_and_isMinOn hN hK ha_nonneg ha_pos hbtilde_pos hγ_pos hint_hard hfeas
  have hseq_eq : alg2PlanSeq hN Z K a btilde γ = fun k ↦ (alg1Seq hN Z K a btilde γ k).1 :=
    funext fun k ↦ (alg2PlanSeq_eq_alg1Seq hN hK ha_nonneg ha_pos hbtilde_pos hγ_pos hint_hard k).2
  rw [hseq_eq]
  exact ⟨Tstar, hTstar_mem, hT_lim, hTstar_min⟩

end Algorithms1And2

end Papers.arxiv_2606_26739
