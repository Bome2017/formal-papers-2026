module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John TM Campbell, "Patterned Numbers: A
   Novel Number Classification with Structural and Quantum Algebraic Perspectives",
   arXiv:2601.07846 (v1), https://arxiv.org/abs/2601.07846. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2601_07846.Defs

/-!
# Patterned-Number Directed Graph, Quantum Walk, and Adiabatic Energy Hamiltonian

This module formalizes Section 9 of Campbell (2026), *Patterned Numbers: A Novel Number
Classification with Structural and Quantum Algebraic Perspectives* (`arXiv:2601.07846v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Patterned-number graph & quantum walk**: `patternedGraph`, `isAcyclic_patternedGraph`,
  `PositionSpace`, `CoinSpace`, `WalkHilbertSpace`, `coinL`, `coinR`, `posCoinProd`,
  `quantumWalkTurnOp`, `quantumWalkTurnOp_norm_le`, `quantumWalkTurnOp_single`,
  `quantumWalkTurnOp_single_L_eq_R`, `quantumWalkTurnOp_posCoinProd_single`.
* **Adiabatic energy Hamiltonian**: `matchCountEnergy`, `matchCountEnergy_bounds`,
  `adiabaticEnergyOp`, `adiabaticEnergyOp_single`, `adiabaticEnergyOp_inner_symm`,
  `patternedEnergyOp`, `norm_sq_le_inner_patternedEnergyOp`.

## Source correspondence

* `main.tex:523-545` (Section 9): `patternedGraph`, `isAcyclic_patternedGraph`,
  `PositionSpace`, `CoinSpace`, `WalkHilbertSpace`, `posCoinProd`, `quantumWalkTurnOp`,
  `quantumWalkTurnOp_norm_le`, `quantumWalkTurnOp_single`, `quantumWalkTurnOp_single_L_eq_R`,
  `quantumWalkTurnOp_posCoinProd_single`.
* `main.tex:546-565` (Section 9, Adiabatic Interpretation): `matchCountEnergy`,
  `matchCountEnergy_bounds`, `adiabaticEnergyOp`, `adiabaticEnergyOp_single`,
  `adiabaticEnergyOp_inner_symm`, `patternedEnergyOp`, `norm_sq_le_inner_patternedEnergyOp`.
-/

public section

namespace Papers.arxiv_2601_07846

open scoped InnerProductSpace ENNReal

/-! ### 1. Patterned-Number Digraph and Discrete Quantum Walk -/

/-- The directed graph on patterned numbers whose edges connect consecutive terms
`(pₙ, pₙ₊₁)` of `patternedSeq`. -/
noncomputable def patternedGraph : Digraph {n : ℕ // IsPatterned n} where
  Adj u v := ∃ k : ℕ, u.1 = patternedSeq k ∧ v.1 = patternedSeq (k + 1)

/-- Definitional unfolding of `patternedGraph`. -/
theorem patternedGraph_def :
    patternedGraph =
      ⟨fun u v ↦ ∃ k : ℕ, u.1 = patternedSeq k ∧ v.1 = patternedSeq (k + 1)⟩ := by rfl

/-- Adjacency characterization for `patternedGraph`. -/
@[simp, grind =]
theorem patternedGraph_adj (u v : {n : ℕ // IsPatterned n}) :
    patternedGraph.Adj u v ↔ ∃ k : ℕ, u.1 = patternedSeq k ∧ v.1 = patternedSeq (k + 1) := by rfl

/-- Every edge of `patternedGraph` connects consecutive terms of `patternedSeq`. -/
theorem patternedGraph_adj_seq (k : ℕ) :
    patternedGraph.Adj
      ⟨patternedSeq k, isPatterned_patternedSeq k⟩
      ⟨patternedSeq (k + 1), isPatterned_patternedSeq (k + 1)⟩ :=
  ⟨k, rfl, rfl⟩

/-- Every directed edge `(u, v)` in `patternedGraph` strictly increases the underlying integer. -/
theorem patternedGraph_adj_lt {u v : {n : ℕ // IsPatterned n}}
    (h : patternedGraph.Adj u v) : u.1 < v.1 := by
  obtain ⟨k, hu, hv⟩ := (patternedGraph_adj u v).mp h
  rw [hu, hv]
  exact patternedSeq_strictMono (Nat.lt_succ_self k)

/-- `patternedGraph` is acyclic, witnessed by the standard `<` order on `ℕ`. -/
theorem isAcyclic_patternedGraph : patternedGraph.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun _ _ h ↦ patternedGraph_adj_lt h⟩

/-- Finite enumeration of the two discrete turn directions `Turn.L` and `Turn.R`. -/
instance instFintypeTurn : Fintype Turn where
  elems := {Turn.L, Turn.R}
  complete c := by cases c <;> simp

/-- `Turn` has cardinality `2`. -/
@[simp]
theorem card_turn : Fintype.card Turn = 2 := by rfl

/-- Position Hilbert space `ℓ²(ℕ, ℂ)` indexed by patterned-number positions `pₙ`. -/
abbrev PositionSpace : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- Two-dimensional complex coin space `span{|L⟩, |R⟩}` modeled as `EuclideanSpace ℂ Turn`. -/
abbrev CoinSpace : Type := EuclideanSpace ℂ Turn

/-- Composite Hilbert space `ℓ²(ℕ × Turn, ℂ)` for the discrete-time quantum walk. -/
abbrev WalkHilbertSpace : Type := lp (fun _ : ℕ × Turn ↦ ℂ) 2

/-- Left-turn basis vector `|L⟩` in `CoinSpace`. -/
noncomputable def coinL : CoinSpace := EuclideanSpace.single Turn.L (1 : ℂ)

/-- Right-turn basis vector `|R⟩` in `CoinSpace`. -/
noncomputable def coinR : CoinSpace := EuclideanSpace.single Turn.R (1 : ℂ)

/-- Definitional unfolding of `coinL`. -/
theorem coinL_def : coinL = EuclideanSpace.single Turn.L (1 : ℂ) := by rfl

/-- Definitional unfolding of `coinR`. -/
theorem coinR_def : coinR = EuclideanSpace.single Turn.R (1 : ℂ) := by rfl

/-- `coinL` and `coinR` are orthogonal unit vectors in `CoinSpace`. -/
theorem coinL_coinR_orthonormal :
    ‖coinL‖ = 1 ∧ ‖coinR‖ = 1 ∧ ⟪coinL, coinR⟫_ℂ = 0 := by
  have h := orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Turn))
  refine ⟨by simp [coinL_def], by simp [coinR_def], ?_⟩
  simpa [coinL_def, coinR_def] using h Turn.L Turn.R

/-- `CoinSpace` is spanned by `coinL` and `coinR`. -/
theorem span_coinL_coinR_eq_top : Submodule.span ℂ {coinL, coinR} = ⊤ := by
  refine eq_top_iff.mpr fun v _ ↦ ?_
  have hv : v = v Turn.L • coinL + v Turn.R • coinR := by
    ext c; cases c <;> simp [coinL_def, coinR_def]
  rw [hv]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma posCoinFun_memℓp (ψ : PositionSpace) (ϕ : CoinSpace) :
    Memℓp (fun p : ℕ × Turn ↦ ψ p.1 * ϕ p.2) 2 := by
  refine memℓp_gen' (C := (‖ψ‖ * ‖ϕ‖) ^ 2) fun s ↦ ?_
  have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp_rw [h2r, Real.rpow_two, norm_mul]
  let K : Finset ℕ := s.image Prod.fst
  have hs_sub : s ⊆ K ×ˢ (Finset.univ : Finset Turn) := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
  have h1 :
      ∑ p ∈ s, (‖ψ p.1‖ * ‖ϕ p.2‖) ^ 2 ≤
        (∑ n ∈ K, ‖ψ n‖ ^ 2) * ∑ c : Turn, ‖ϕ c‖ ^ 2 := by
    calc ∑ p ∈ s, (‖ψ p.1‖ * ‖ϕ p.2‖) ^ 2
      _ ≤ ∑ p ∈ K ×ˢ (Finset.univ : Finset Turn), (‖ψ p.1‖ * ‖ϕ p.2‖) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ by positivity
      _ = ∑ n ∈ K, ∑ c : Turn, ‖ψ n‖ ^ 2 * ‖ϕ c‖ ^ 2 := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          ring
      _ = (∑ n ∈ K, ‖ψ n‖ ^ 2) * ∑ c : Turn, ‖ϕ c‖ ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hψ : ∑ n ∈ K, ‖ψ n‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    simpa [h2r] using lp.sum_rpow_le_norm_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ψ K
  have hϕ : ∑ c : Turn, ‖ϕ c‖ ^ 2 = ‖ϕ‖ ^ 2 := (EuclideanSpace.norm_sq_eq ϕ).symm
  have hmul : (∑ n ∈ K, ‖ψ n‖ ^ 2) * ∑ c : Turn, ‖ϕ c‖ ^ 2 ≤ (‖ψ‖ * ‖ϕ‖) ^ 2 := by
    rw [hϕ, mul_pow]
    exact mul_le_mul_of_nonneg_right hψ (sq_nonneg _)
  exact h1.trans hmul

/-- Pure tensor product embedding `|ψ⟩ ⊗ |ϕ⟩` of a position state `ψ : PositionSpace` and a
coin state `ϕ : CoinSpace` into `WalkHilbertSpace`. -/
noncomputable def posCoinProd (ψ : PositionSpace) (ϕ : CoinSpace) : WalkHilbertSpace :=
  ⟨fun p ↦ ψ p.1 * ϕ p.2, posCoinFun_memℓp ψ ϕ⟩

/-- Pointwise coordinate formula for `posCoinProd`. -/
@[simp]
theorem posCoinProd_apply (ψ : PositionSpace) (ϕ : CoinSpace) (n : ℕ) (c : Turn) :
    posCoinProd ψ ϕ (n, c) = ψ n * ϕ c := by rfl

/-- Tensor embedding of `|pₙ⟩ ⊗ |L⟩` equals `lp.single 2 (n, Turn.L) 1`. -/
@[simp]
theorem posCoinProd_single_L (n : ℕ) :
    posCoinProd (lp.single 2 n 1) coinL = lp.single 2 (n, Turn.L) 1 := by
  ext ⟨m, d⟩
  simp only [posCoinProd_apply, coinL_def, lp.single_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases hm : m = n <;> cases d <;> simp [hm]

/-- Tensor embedding of `|pₙ⟩ ⊗ |R⟩` equals `lp.single 2 (n, Turn.R) 1`. -/
@[simp]
theorem posCoinProd_single_R (n : ℕ) :
    posCoinProd (lp.single 2 n 1) coinR = lp.single 2 (n, Turn.R) 1 := by
  ext ⟨m, d⟩
  simp only [posCoinProd_apply, coinR_def, lp.single_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases hm : m = n <;> cases d <;> simp [hm]

private noncomputable def quantumWalkTurnFun (f : WalkHilbertSpace) : ℕ × Turn → ℂ
  | (0, _) => 0
  | (n + 1, d) =>
      if d = turnOp (patternedSeq n) then f (n, Turn.L) + f (n, Turn.R) else 0

private lemma quantumWalkTurnFun_eq (f : WalkHilbertSpace) (m : ℕ) (d : Turn) :
    quantumWalkTurnFun f (m, d) =
      if m = 0 then 0
      else if d = turnOp (patternedSeq (m - 1)) then
        f (m - 1, Turn.L) + f (m - 1, Turn.R)
      else 0 := by cases m <;> rfl

private lemma quantumWalkTurnFun_sum_turn (f : WalkHilbertSpace) (n : ℕ) :
    ∑ d : Turn, ‖quantumWalkTurnFun f (n + 1, d)‖ ^ 2 ≤
      2 * ∑ c : Turn, ‖f (n, c)‖ ^ 2 := by
  have hturn : (Finset.univ : Finset Turn) = {Turn.L, Turn.R} := by decide
  have hLR : Turn.L ≠ Turn.R := by decide
  rw [hturn, Finset.sum_pair hLR, Finset.sum_pair hLR]
  have hcases :
      ‖quantumWalkTurnFun f (n + 1, Turn.L)‖ ^ 2 +
        ‖quantumWalkTurnFun f (n + 1, Turn.R)‖ ^ 2 =
        ‖f (n, Turn.L) + f (n, Turn.R)‖ ^ 2 := by
    cases hτ : turnOp (patternedSeq n) <;> simp [quantumWalkTurnFun, hτ, hLR, hLR.symm]
  have h1 : ‖f (n, Turn.L) + f (n, Turn.R)‖ ^ 2 ≤
      (‖f (n, Turn.L)‖ + ‖f (n, Turn.R)‖) ^ 2 := by gcongr; exact norm_add_le _ _
  rw [hcases]
  nlinarith [sq_nonneg (‖f (n, Turn.L)‖ - ‖f (n, Turn.R)‖)]

private lemma quantumWalkTurnFun_finset_sum_le (f : WalkHilbertSpace)
    (s : Finset (ℕ × Turn)) :
    ∑ p ∈ s, ‖quantumWalkTurnFun f p‖ ^ (2 : ℝ≥0∞).toReal ≤ (Real.sqrt 2 * ‖f‖) ^ 2 := by
  have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp_rw [h2r, Real.rpow_two]
  let K : Finset ℕ := s.image Prod.fst
  let K' : Finset ℕ := (K.erase 0).image (· - 1)
  have hs_sub : s ⊆ K ×ˢ (Finset.univ : Finset Turn) := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
  have hstep1 :
      ∑ p ∈ s, ‖quantumWalkTurnFun f p‖ ^ 2 ≤
        ∑ m ∈ K, ∑ d : Turn, ‖quantumWalkTurnFun f (m, d)‖ ^ 2 := by
    calc ∑ p ∈ s, ‖quantumWalkTurnFun f p‖ ^ 2
      _ ≤ ∑ p ∈ K ×ˢ (Finset.univ : Finset Turn), ‖quantumWalkTurnFun f p‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ by positivity
      _ = ∑ m ∈ K, ∑ d : Turn, ‖quantumWalkTurnFun f (m, d)‖ ^ 2 := Finset.sum_product _ _ _
  have hstep2 :
      ∑ m ∈ K, ∑ d : Turn, ‖quantumWalkTurnFun f (m, d)‖ ^ 2 =
        ∑ n ∈ K', ∑ d : Turn, ‖quantumWalkTurnFun f (n + 1, d)‖ ^ 2 := by
    have herase :
        ∑ m ∈ K, ∑ d : Turn, ‖quantumWalkTurnFun f (m, d)‖ ^ 2 =
          ∑ m ∈ K.erase 0, ∑ d : Turn, ‖quantumWalkTurnFun f (m, d)‖ ^ 2 := by
      by_cases h0 : 0 ∈ K
      · rw [← Finset.add_sum_erase K _ h0]; simp [quantumWalkTurnFun]
      · rw [Finset.erase_eq_of_notMem h0]
    rw [herase]
    refine Finset.sum_nbij' (fun m ↦ m - 1) (fun n ↦ n + 1)
      (fun _ hm ↦ Finset.mem_image_of_mem _ hm) ?_ ?_ (fun _ _ ↦ by simp) ?_
    · intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero (Finset.mem_erase.mp hm).1)]
    · intro m hm; exact Nat.sub_add_cancel (Nat.pos_of_ne_zero (Finset.mem_erase.mp hm).1)
    · intro m hm; rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (Finset.mem_erase.mp hm).1)]
  have hstep3 :
      ∑ n ∈ K', ∑ d : Turn, ‖quantumWalkTurnFun f (n + 1, d)‖ ^ 2 ≤
        2 * ∑ p ∈ K' ×ˢ (Finset.univ : Finset Turn), ‖f p‖ ^ 2 := by
    rw [Finset.sum_product, Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ ↦ quantumWalkTurnFun_sum_turn f n
  have hstep4 : ∑ p ∈ K' ×ˢ (Finset.univ : Finset Turn), ‖f p‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    simpa [h2r] using
      lp.sum_rpow_le_norm_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
        (K' ×ˢ (Finset.univ : Finset Turn))
  have hsq2 : (Real.sqrt 2 * ‖f‖) ^ 2 = 2 * ‖f‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith

private lemma quantumWalkTurnFun_memℓp (f : WalkHilbertSpace) :
    Memℓp (quantumWalkTurnFun f) 2 :=
  memℓp_gen' (quantumWalkTurnFun_finset_sum_le f)

private noncomputable def quantumWalkTurnLM : WalkHilbertSpace →ₗ[ℂ] WalkHilbertSpace where
  toFun f := ⟨quantumWalkTurnFun f, quantumWalkTurnFun_memℓp f⟩
  map_add' f g := by
    ext ⟨m, d⟩
    cases m with
    | zero =>
      change quantumWalkTurnFun (f + g) (0, d) =
        quantumWalkTurnFun f (0, d) + quantumWalkTurnFun g (0, d)
      simp [quantumWalkTurnFun]
    | succ n =>
      dsimp only [quantumWalkTurnFun, lp.coeFn_add, Pi.add_apply]
      split_ifs <;> simp only [add_add_add_comm, add_zero]
  map_smul' c f := by
    ext ⟨m, d⟩
    cases m with
    | zero => simp [quantumWalkTurnFun]
    | succ n =>
      dsimp only [quantumWalkTurnFun, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      split_ifs <;> simp [mul_add]

/-- Discrete-time quantum walk turn operator `U_τ` on `WalkHilbertSpace`, sending `|pₙ⟩|c⟩` to
`|pₙ₊₁⟩|τ(pₙ)⟩`. -/
noncomputable def quantumWalkTurnOp : WalkHilbertSpace →L[ℂ] WalkHilbertSpace :=
  LinearMap.mkContinuous quantumWalkTurnLM (Real.sqrt 2) fun f ↦ by
    refine lp.norm_le_of_forall_sum_le (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (by positivity) fun s ↦ ?_
    dsimp only [quantumWalkTurnLM, LinearMap.coe_mk, AddHom.coe_mk]
    conv_rhs => rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two]
    exact quantumWalkTurnFun_finset_sum_le f s

/-- Pointwise coordinate formula for `quantumWalkTurnOp`. -/
@[simp]
theorem quantumWalkTurnOp_apply (f : WalkHilbertSpace) (m : ℕ) (d : Turn) :
    quantumWalkTurnOp f (m, d) =
      if m = 0 then 0
      else if d = turnOp (patternedSeq (m - 1)) then
        f (m - 1, Turn.L) + f (m - 1, Turn.R)
      else 0 :=
  quantumWalkTurnFun_eq f m d

/-- Operator norm bound `‖quantumWalkTurnOp‖ ≤ √2`. -/
theorem opNorm_quantumWalkTurnOp_le : ‖quantumWalkTurnOp‖ ≤ Real.sqrt 2 :=
  LinearMap.mkContinuous_norm_le quantumWalkTurnLM (Real.sqrt_nonneg 2) _

/-- Norm bound `‖quantumWalkTurnOp f‖ ≤ √2 * ‖f‖` for every state `f : WalkHilbertSpace`. -/
theorem quantumWalkTurnOp_norm_le (f : WalkHilbertSpace) :
    ‖quantumWalkTurnOp f‖ ≤ Real.sqrt 2 * ‖f‖ :=
  (ContinuousLinearMap.le_opNorm quantumWalkTurnOp f).trans
    (mul_le_mul_of_nonneg_right opNorm_quantumWalkTurnOp_le (norm_nonneg f))

/-- Basis action of `quantumWalkTurnOp` on a localized state `|pₙ⟩|c⟩` with amplitude `z`. -/
theorem quantumWalkTurnOp_single_smul (n : ℕ) (c : Turn) (z : ℂ) :
    quantumWalkTurnOp (lp.single 2 (n, c) z) =
      lp.single 2 (n + 1, turnOp (patternedSeq n)) z := by
  ext ⟨m, d⟩
  cases m with
  | zero =>
    have hne : (0, d) ≠ (n + 1, turnOp (patternedSeq n)) := by simp
    simp [lp.single_apply, hne]
  | succ k =>
    rw [quantumWalkTurnOp_apply]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, lp.single_apply, Pi.single_apply, Prod.mk.injEq, Nat.succ.injEq]
    by_cases hk : k = n
    · subst hk
      by_cases hd : d = turnOp (patternedSeq k)
      · subst hd; cases c <;> simp
      · simp [hd]
    · simp [hk]

/-- Basis action `U_τ |pₙ⟩|c⟩ = |pₙ₊₁⟩|τ(pₙ)⟩`. -/
@[simp]
theorem quantumWalkTurnOp_single (n : ℕ) (c : Turn) :
    quantumWalkTurnOp (lp.single 2 (n, c) 1) =
      lp.single 2 (n + 1, turnOp (patternedSeq n)) 1 :=
  quantumWalkTurnOp_single_smul n c 1

/-- Coin collapse: `U_τ` maps both `|pₙ⟩|L⟩` and `|pₙ⟩|R⟩` to `|pₙ₊₁⟩|τ(pₙ)⟩`. -/
theorem quantumWalkTurnOp_single_L_eq_R (n : ℕ) :
    quantumWalkTurnOp (lp.single 2 (n, Turn.L) 1) =
      quantumWalkTurnOp (lp.single 2 (n, Turn.R) 1) := by simp

/-- Action of `quantumWalkTurnOp` on a pure tensor state `|pₙ⟩ ⊗ |ϕ⟩`. -/
theorem quantumWalkTurnOp_posCoinProd_single (n : ℕ) (ϕ : CoinSpace) :
    quantumWalkTurnOp (posCoinProd (lp.single 2 n 1) ϕ) =
      (ϕ Turn.L + ϕ Turn.R) •
        posCoinProd (lp.single 2 (n + 1) 1)
          (if turnOp (patternedSeq n) = Turn.L then coinL else coinR) := by
  ext ⟨m, d⟩
  cases m with
  | zero =>
    simp only [quantumWalkTurnOp_apply, ↓reduceIte, lp.coeFn_smul, Pi.smul_apply,
      posCoinProd_apply, lp.single_apply, Pi.single_apply, Nat.zero_ne_add_one, ↓reduceIte,
      zero_mul, smul_eq_mul, mul_zero]
  | succ k =>
    rw [quantumWalkTurnOp_apply]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      posCoinProd_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply,
      Nat.succ.injEq, smul_eq_mul]
    by_cases hk : k = n
    · subst hk
      cases hτ : turnOp (patternedSeq k) <;> cases d <;> simp [coinL_def, coinR_def]
    · simp [hk]

/-! ### 2. Adiabatic Energy Hamiltonian -/

/-- Match-count energy `E(pₙ) = |D(pₙ) ∩ Δ(pₙ)|` assigned to the `n`-th patterned number. -/
noncomputable def matchCountEnergy (n : ℕ) : ℝ :=
  ((turnMatchFinset (patternedSeq n)).card : ℝ)

/-- Definitional unfolding of `matchCountEnergy`. -/
theorem matchCountEnergy_def (n : ℕ) :
    matchCountEnergy n = ((turnMatchFinset (patternedSeq n)).card : ℝ) := by rfl

private lemma turnMatchFinset_subset_Icc (m : ℕ) :
    turnMatchFinset m ⊆ Finset.Icc 1 9 := fun d hd ↦ by
  rcases mem_turnMatchFinset.mp hd with ⟨hdvd, hm0, hdig⟩
  have hd0 : d ≠ 0 := by rintro rfl; exact hm0 (zero_dvd_iff.mp hdvd)
  have hd9 : d < 10 := Nat.digits_lt_base (by decide) hdig
  exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0, by omega⟩

/-- Lower bound `1 ≤ matchCountEnergy n`. -/
theorem one_le_matchCountEnergy (n : ℕ) : 1 ≤ matchCountEnergy n := by
  rw [matchCountEnergy_def]
  have hne := isPatterned_iff_turnMatchFinset_nonempty.mp (isPatterned_patternedSeq n)
  exact_mod_cast hne.card_pos

/-- Upper bound `matchCountEnergy n ≤ 9`. -/
theorem matchCountEnergy_le_nine (n : ℕ) : matchCountEnergy n ≤ 9 := by
  rw [matchCountEnergy_def]
  have hcard := Finset.card_le_card (turnMatchFinset_subset_Icc (patternedSeq n))
  rw [show (Finset.Icc 1 9).card = 9 by decide] at hcard
  exact_mod_cast hcard

/-- Two-sided energy bounds `1 ≤ E(pₙ) ≤ 9` for `matchCountEnergy`. -/
theorem matchCountEnergy_bounds (n : ℕ) :
    1 ≤ matchCountEnergy n ∧ matchCountEnergy n ≤ 9 :=
  ⟨one_le_matchCountEnergy n, matchCountEnergy_le_nine n⟩

/-- Uniform bound `∃ C, ∀ n, |matchCountEnergy n| ≤ C` with `C = 9`. -/
theorem matchCountEnergy_bdd : ∃ C : ℝ, ∀ n, |matchCountEnergy n| ≤ C := by
  refine ⟨9, fun n ↦ ?_⟩
  obtain ⟨h1, h9⟩ := matchCountEnergy_bounds n
  rwa [abs_of_nonneg (by linarith)]

private lemma adiabaticEnergy_memℓp (E : ℕ → ℝ) (hE : ∃ C, ∀ n, |E n| ≤ C)
    (x : PositionSpace) : Memℓp (fun n ↦ (E n : ℂ) * x n) 2 := by
  obtain ⟨C, hC⟩ := hE
  refine ((lp.memℓp x).norm.const_mul C).mono fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC n) (norm_nonneg (x n))

private noncomputable def adiabaticEnergyLM (E : ℕ → ℝ) (hE : ∃ C, ∀ n, |E n| ≤ C) :
    PositionSpace →ₗ[ℂ] PositionSpace where
  toFun x := ⟨fun n ↦ (E n : ℂ) * x n, adiabaticEnergy_memℓp E hE x⟩
  map_add' x y := by
    ext n; change (E n : ℂ) * (x + y) n = (E n : ℂ) * x n + (E n : ℂ) * y n
    rw [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c x := by ext n; simp [mul_left_comm]

/-- Bounded diagonal Hamiltonian `H = ∑ₙ E(n) |pₙ⟩⟨pₙ|` on `PositionSpace` for any uniformly
bounded real energy sequence `E`. -/
noncomputable def adiabaticEnergyOp (E : ℕ → ℝ) (hE : ∃ C, ∀ n, |E n| ≤ C) :
    PositionSpace →L[ℂ] PositionSpace :=
  LinearMap.mkContinuous (adiabaticEnergyLM E hE) (Classical.choose hE) fun x ↦ by
    let C := Classical.choose hE
    have hC : ∀ n, |E n| ≤ C := Classical.choose_spec hE
    have hC_nonneg : 0 ≤ C := (abs_nonneg (E 0)).trans (hC 0)
    have hmono : ‖adiabaticEnergyLM E hE x‖ ≤ ‖(C : ℂ) • x‖ := by
      refine lp.norm_mono (by simp : (2 : ℝ≥0∞) ≠ 0) fun n ↦ ?_
      change ‖(E n : ℂ) * x n‖ ≤ ‖(C : ℂ) * x n‖
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hC_nonneg]
      exact mul_le_mul_of_nonneg_right (hC n) (norm_nonneg (x n))
    have hsmul : ‖(C : ℂ) • x‖ = C * ‖x‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC_nonneg]
    exact hmono.trans_eq hsmul

/-- Pointwise coordinate formula `(adiabaticEnergyOp E hE x) n = (E n : ℂ) * x n`. -/
@[simp]
theorem adiabaticEnergyOp_apply (E : ℕ → ℝ) (hE : ∃ C, ∀ n, |E n| ≤ C)
    (x : PositionSpace) (n : ℕ) :
    adiabaticEnergyOp E hE x n = (E n : ℂ) * x n := by rfl

/-- Eigenstate action `H |pₙ⟩ = E(n) |pₙ⟩` on position basis vectors. -/
@[simp]
theorem adiabaticEnergyOp_single (E : ℕ → ℝ) (hE : ∃ C, ∀ n, |E n| ≤ C) (n : ℕ) :
    adiabaticEnergyOp E hE (lp.single 2 n 1) = (E n : ℂ) • lp.single 2 n 1 := by
  ext m
  simp only [adiabaticEnergyOp_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
    Pi.single_apply, smul_eq_mul]
  by_cases hm : m = n
  · subst hm; simp
  · simp [hm]

/-- Self-adjointness of `adiabaticEnergyOp E hE` with respect to the Hilbert inner product. -/
theorem adiabaticEnergyOp_inner_symm (E : ℕ → ℝ) (hE : ∃ C, ∀ n, |E n| ≤ C)
    (x y : PositionSpace) :
    ⟪x, adiabaticEnergyOp E hE y⟫_ℂ = ⟪adiabaticEnergyOp E hE x, y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [adiabaticEnergyOp_apply, adiabaticEnergyOp_apply]
  change ⟪x n, (E n : ℂ) • y n⟫_ℂ = ⟪(E n : ℂ) • x n, y n⟫_ℂ
  rw [inner_smul_right, inner_smul_left, Complex.conj_ofReal]

/-- Patterned-number adiabatic energy Hamiltonian with energies `matchCountEnergy n`. -/
noncomputable def patternedEnergyOp : PositionSpace →L[ℂ] PositionSpace :=
  adiabaticEnergyOp matchCountEnergy matchCountEnergy_bdd

/-- Definitional unfolding of `patternedEnergyOp`. -/
theorem patternedEnergyOp_def :
    patternedEnergyOp = adiabaticEnergyOp matchCountEnergy matchCountEnergy_bdd := by rfl

/-- Pointwise coordinate formula for `patternedEnergyOp`. -/
@[simp]
theorem patternedEnergyOp_apply (x : PositionSpace) (n : ℕ) :
    patternedEnergyOp x n = (matchCountEnergy n : ℂ) * x n := by rfl

/-- Eigenstate action `patternedEnergyOp |pₙ⟩ = matchCountEnergy n • |pₙ⟩`. -/
@[simp]
theorem patternedEnergyOp_single (n : ℕ) :
    patternedEnergyOp (lp.single 2 n 1) = (matchCountEnergy n : ℂ) • lp.single 2 n 1 :=
  adiabaticEnergyOp_single matchCountEnergy matchCountEnergy_bdd n

/-- Self-adjointness of `patternedEnergyOp`. -/
theorem patternedEnergyOp_inner_symm (x y : PositionSpace) :
    ⟪x, patternedEnergyOp y⟫_ℂ = ⟪patternedEnergyOp x, y⟫_ℂ :=
  adiabaticEnergyOp_inner_symm matchCountEnergy matchCountEnergy_bdd x y

/-- Positivity bound `‖x‖ ^ 2 ≤ (⟪x, patternedEnergyOp x⟫_ℂ).re`. -/
theorem norm_sq_le_inner_patternedEnergyOp (x : PositionSpace) :
    ‖x‖ ^ 2 ≤ (⟪x, patternedEnergyOp x⟫_ℂ).re := by
  have re_inner (y : PositionSpace) :
      (⟪x, y⟫_ℂ).re = ∑' n, (⟪x n, y n⟫_ℂ).re := by
    rw [lp.inner_eq_tsum]
    exact Complex.reCLM.map_tsum (lp.summable_inner x y)
  have hnorm : ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) x
  rw [hnorm, re_inner x, re_inner (patternedEnergyOp x)]
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    (Complex.reCLM.summable (lp.summable_inner x x))
    (Complex.reCLM.summable (lp.summable_inner x (patternedEnergyOp x)))
  change (⟪x n, x n⟫_ℂ).re ≤ (⟪x n, (matchCountEnergy n : ℂ) • x n⟫_ℂ).re
  rw [inner_smul_right, Complex.re_ofReal_mul]
  have hre : 0 ≤ (⟪x n, x n⟫_ℂ).re := by
    have hsq : ‖x n‖ ^ 2 = RCLike.re ⟪x n, x n⟫_ℂ := norm_sq_eq_re_inner (𝕜 := ℂ) (x n)
    change 0 ≤ RCLike.re ⟪x n, x n⟫_ℂ
    rw [← hsq]; exact sq_nonneg _
  nlinarith [one_le_matchCountEnergy n]

end Papers.arxiv_2601_07846
