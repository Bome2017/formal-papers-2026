module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Exact
   Noise Limits for Bounded Scalar Stabilization Experiments", arXiv:2609.39895 (v1),
   https://arxiv.org/abs/2609.39895. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_39895.Defs

/-!
# One-Step Difference Energy Certificates and Dual Lower Bound

Formalizes Section IV-A (`\label{sec:construction}`, equations `\eqref{eq:energy}`,
`\eqref{eq:sufficient}`, and `\eqref{eq:dual}`) of Peregudin and Dinh (`arXiv:2609.39895v1`),
establishing the one-step system and separation difference operators `F = I - a S` and
`G = S - λ I`, their finite-horizon adjoints, the joint energy functional `J_{c,λ,T}(q)`,
its sufficient separation certificate for common stabilizing gains, and its Lagrangian dual
lower bound.

## Main declarations

* `Papers.«arxiv-2609.39895».shiftBackward`, `Papers.«arxiv-2609.39895».opF`,
  `Papers.«arxiv-2609.39895».opG`, `Papers.«arxiv-2609.39895».opFAdj`,
  `Papers.«arxiv-2609.39895».opGAdj`: discrete-time backward shift, one-step difference
  operators `F = I - a S` and `G = S - λ I`, and their finite-horizon adjoints.
* `Papers.«arxiv-2609.39895».innerProd_opF_eq`, `Papers.«arxiv-2609.39895».innerProd_opG_eq`,
  `Papers.«arxiv-2609.39895».opF_opG_comm`: finite-horizon adjoint identities and operator
  commutativity `F G = G F`.
* `Papers.«arxiv-2609.39895».energyFunctional`, `Papers.«arxiv-2609.39895».energyFunctional_le`,
  `Papers.«arxiv-2609.39895».exists_minimizer_energyFunctional`,
  `Papers.«arxiv-2609.39895».exists_minimizer_energyFunctional_witness`:
  joint generation-plus-separation energy `J_{c,λ,T}(q)`, variational upper bound, and
  attainment of the infimum.
* `Papers.«arxiv-2609.39895».sufficient_energy_certificate`,
  `Papers.«arxiv-2609.39895».sufficient_energy_certificate_commonQuadratic`,
  `Papers.«arxiv-2609.39895».sufficient_energy_certificate_individual`,
  `Papers.«arxiv-2609.39895».sufficient_energy_certificate_nondegenerate_witness`: strict lower
  bound `J_{c,λ,T}(q) > (1 + c) δ² T` for all `|λ| ≤ 1` guarantees a successful input across
  all three stabilization certificate levels.
* `Papers.«arxiv-2609.39895».dual_energy_lower_bound`: dual lower bound on `J_{c,λ,T}(q)`.

## Source correspondence

* Section IV-A (`\eqref{eq:energy}`): `shiftBackward`, `opF`, `opG`, `energyFunctional`,
  `exists_minimizer_energyFunctional`.
* Section IV-A (`\eqref{eq:sufficient}`): `sufficient_energy_certificate`,
  `sufficient_energy_certificate_commonQuadratic`, `sufficient_energy_certificate_individual`.
* Section IV-A (`\eqref{eq:dual}`): `opFAdj`, `opGAdj`, `innerProd_opF_eq`, `innerProd_opG_eq`,
  `opF_opG_comm`, `dual_energy_lower_bound`.
-/

public section

namespace Papers.arxiv_2609_39895

/-! ### One-Step Shift and Difference Operators -/

/-- Zero-padded backward shift `(S z)_0 = 0`, `(S z)_{k+1} = z_k`. -/
def shiftBackward (z : ℕ → ℝ) : ℕ → ℝ :=
  fun k ↦ if k = 0 then 0 else z (k - 1)

theorem shiftBackward_def (z : ℕ → ℝ) :
    shiftBackward z = fun k ↦ if k = 0 then 0 else z (k - 1) := by
  unfold shiftBackward; rfl

@[simp]
theorem shiftBackward_zero (z : ℕ → ℝ) : shiftBackward z 0 = 0 := by
  simp [shiftBackward]

@[simp]
theorem shiftBackward_succ (z : ℕ → ℝ) (k : ℕ) : shiftBackward z (k + 1) = z k := by
  simp [shiftBackward]

/-- One-step system difference operator `F = I - a S`. -/
def opF (a : ℝ) (z : ℕ → ℝ) : ℕ → ℝ :=
  fun k ↦ z k - a * shiftBackward z k

theorem opF_def (a : ℝ) (z : ℕ → ℝ) :
    opF a z = fun k ↦ z k - a * shiftBackward z k := by
  unfold opF; rfl

@[simp]
theorem opF_apply (a : ℝ) (z : ℕ → ℝ) (k : ℕ) :
    opF a z k = z k - a * shiftBackward z k := by
  unfold opF; rfl

/-- One-step separation difference operator `G = S - λ I`. -/
def opG (lam : ℝ) (z : ℕ → ℝ) : ℕ → ℝ :=
  fun k ↦ shiftBackward z k - lam * z k

theorem opG_def (lam : ℝ) (z : ℕ → ℝ) :
    opG lam z = fun k ↦ shiftBackward z k - lam * z k := by
  unfold opG; rfl

@[simp]
theorem opG_apply (lam : ℝ) (z : ℕ → ℝ) (k : ℕ) :
    opG lam z k = shiftBackward z k - lam * z k := by
  unfold opG; rfl

/-- Finite-horizon adjoint `F^⊤` of `F = I - a S` on `Finset.range T`. -/
def opFAdj (a : ℝ) (T : ℕ) (h : ℕ → ℝ) : ℕ → ℝ :=
  fun k ↦ h k - if k + 1 < T then a * h (k + 1) else 0

theorem opFAdj_def (a : ℝ) (T : ℕ) (h : ℕ → ℝ) :
    opFAdj a T h = fun k ↦ h k - if k + 1 < T then a * h (k + 1) else 0 := by
  unfold opFAdj; rfl

@[simp]
theorem opFAdj_apply (a : ℝ) (T : ℕ) (h : ℕ → ℝ) (k : ℕ) :
    opFAdj a T h k = h k - if k + 1 < T then a * h (k + 1) else 0 := by
  unfold opFAdj; rfl

/-- Finite-horizon adjoint `G^⊤` of `G = S - λ I` on `Finset.range T`. -/
def opGAdj (lam : ℝ) (T : ℕ) (h : ℕ → ℝ) : ℕ → ℝ :=
  fun k ↦ (if k + 1 < T then h (k + 1) else 0) - lam * h k

theorem opGAdj_def (lam : ℝ) (T : ℕ) (h : ℕ → ℝ) :
    opGAdj lam T h = fun k ↦ (if k + 1 < T then h (k + 1) else 0) - lam * h k := by
  unfold opGAdj; rfl

@[simp]
theorem opGAdj_apply (lam : ℝ) (T : ℕ) (h : ℕ → ℝ) (k : ℕ) :
    opGAdj lam T h k = (if k + 1 < T then h (k + 1) else 0) - lam * h k := by
  unfold opGAdj; rfl

private theorem innerProd_shiftBackward_eq (T : ℕ) (y h : ℕ → ℝ) :
    innerProd T (shiftBackward y) h =
      innerProd T y (fun k ↦ if k + 1 < T then h (k + 1) else 0) := by
  cases T with
  | zero => simp [innerProd_def]
  | succ m =>
    rw [innerProd_def, innerProd_def, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [shiftBackward_zero, zero_mul, add_zero, shiftBackward_succ, lt_self_iff_false,
      ↓reduceIte, mul_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k + 1 < m + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hk)
    simp [hk']

theorem innerProd_opF_eq (a : ℝ) (T : ℕ) (y h : ℕ → ℝ) :
    innerProd T (opF a y) h = innerProd T y (opFAdj a T h) := by
  have hshift := innerProd_shiftBackward_eq T y h
  simp only [innerProd_def, opF_apply, opFAdj_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib] at hshift ⊢
  congr 1
  calc
    ∑ k ∈ Finset.range T, a * shiftBackward y k * h k =
        a * ∑ k ∈ Finset.range T, shiftBackward y k * h k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = a * ∑ k ∈ Finset.range T, y k * (if k + 1 < T then h (k + 1) else 0) := by
      rw [hshift]
    _ = ∑ k ∈ Finset.range T, y k * (if k + 1 < T then a * h (k + 1) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring

theorem innerProd_opG_eq (lam : ℝ) (T : ℕ) (y h : ℕ → ℝ) :
    innerProd T (opG lam y) h = innerProd T y (opGAdj lam T h) := by
  have hshift := innerProd_shiftBackward_eq T y h
  simp only [innerProd_def, opG_apply, opGAdj_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib] at hshift ⊢
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

theorem opF_opG_comm (a lam : ℝ) (z : ℕ → ℝ) :
    opF a (opG lam z) = opG lam (opF a z) := by
  ext k
  cases k with
  | zero => simp [opF_apply, opG_apply]
  | succ k =>
    simp only [opF_apply, opG_apply, shiftBackward_succ]
    ring

/-- Joint trajectory-generation and separation-obstruction energy functional `J_{c,λ,T}(q)`. -/
noncomputable def energyFunctional (a c lam : ℝ) (T : ℕ) (q : ℕ → ℝ) : ℝ :=
  sInf { val : ℝ | ∃ y : ℕ → ℝ,
    val = l2NormSq T (fun k ↦ opF a y k - q k) + c * l2NormSq T (opG lam y) }

theorem energyFunctional_def (a c lam : ℝ) (T : ℕ) (q : ℕ → ℝ) :
    energyFunctional a c lam T q =
      sInf { val : ℝ | ∃ y : ℕ → ℝ,
        val = l2NormSq T (fun k ↦ opF a y k - q k) + c * l2NormSq T (opG lam y) } := by
  unfold energyFunctional; rfl

private theorem energySet_bddBelow {a c lam : ℝ} (hc : 0 ≤ c) (T : ℕ) (q : ℕ → ℝ) :
    BddBelow { val : ℝ | ∃ y : ℕ → ℝ,
      val = l2NormSq T (fun k ↦ opF a y k - q k) + c * l2NormSq T (opG lam y) } := by
  refine ⟨0, ?_⟩
  rintro val ⟨y, rfl⟩
  exact add_nonneg (l2NormSq_nonneg T _) (mul_nonneg hc (l2NormSq_nonneg T _))

theorem energyFunctional_le {a c lam : ℝ} (hc : 0 ≤ c) (T : ℕ) (q y : ℕ → ℝ) :
    energyFunctional a c lam T q ≤
      l2NormSq T (fun k ↦ opF a y k - q k) + c * l2NormSq T (opG lam y) := by
  rw [energyFunctional_def]
  exact csInf_le (energySet_bddBelow hc T q) ⟨y, rfl⟩

/-- The infimum defining `J_{c,λ,T}(q)` is attained for all `c ≥ 0` and all `T : ℕ`. -/
theorem exists_minimizer_energyFunctional {a c lam : ℝ} (hc : 0 ≤ c) (T : ℕ) (q : ℕ → ℝ) :
    ∃ y : ℕ → ℝ,
      energyFunctional a c lam T q =
        l2NormSq T (fun k ↦ opF a y k - q k) + c * l2NormSq T (opG lam y) := by
  let B : ℝ := energyFunctional a c lam T q + 1
  have hJ_nonneg : 0 ≤ energyFunctional a c lam T q := by
    rw [energyFunctional_def]
    exact le_csInf ⟨_, ⟨fun _ ↦ 0, rfl⟩⟩ fun val ⟨y, hy⟩ ↦ by
      rw [hy]
      exact add_nonneg (l2NormSq_nonneg T _) (mul_nonneg hc (l2NormSq_nonneg T _))
  have hJ_lt_B : energyFunctional a c lam T q < B := by dsimp [B]; linarith
  let R : ℕ → ℝ := Nat.rec 0 (fun k r ↦ Real.sqrt B + |q k| + |a| * r)
  have hR_nonneg : ∀ k : ℕ, 0 ≤ R k := by
    intro k
    induction k with
    | zero => simp [R]
    | succ k ih =>
      dsimp [R]
      positivity
  have hbound : ∀ (y : ℕ → ℝ),
      l2NormSq T (fun k ↦ opF a y k - q k) ≤ B →
      ∀ k : ℕ, k < T → |y k| ≤ R (k + 1) := by
    intro y hyB k hk
    induction k with
    | zero =>
      have hterm : (opF a y 0 - q 0) ^ 2 ≤ l2NormSq T (fun j ↦ opF a y j - q j) := by
        rw [l2NormSq_def]
        exact Finset.single_le_sum (f := fun j ↦ (opF a y j - q j) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_range.mpr hk)
      have habs : |opF a y 0 - q 0| ≤ Real.sqrt B := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (le_trans hterm hyB)
      have hy0 : y 0 = (opF a y 0 - q 0) + q 0 := by
        simp only [opF_apply, shiftBackward_zero, mul_zero, sub_zero]
        ring
      calc
        |y 0| = |(opF a y 0 - q 0) + q 0| := by rw [hy0]
        _ ≤ |opF a y 0 - q 0| + |q 0| := abs_add_le _ _
        _ ≤ Real.sqrt B + |q 0| := by linarith
        _ = R 1 := by simp [R]
    | succ m ih =>
      have hm : m < T := Nat.lt_of_succ_lt hk
      have ihm : |y m| ≤ R (m + 1) := ih hm
      have hterm : (opF a y (m + 1) - q (m + 1)) ^ 2 ≤
          l2NormSq T (fun j ↦ opF a y j - q j) := by
        rw [l2NormSq_def]
        exact Finset.single_le_sum (f := fun j ↦ (opF a y j - q j) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_range.mpr hk)
      have habs : |opF a y (m + 1) - q (m + 1)| ≤ Real.sqrt B := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (le_trans hterm hyB)
      have hym : y (m + 1) = (opF a y (m + 1) - q (m + 1)) + q (m + 1) + a * y m := by
        simp only [opF_apply, shiftBackward_succ]
        ring
      calc
        |y (m + 1)| = |(opF a y (m + 1) - q (m + 1)) + q (m + 1) + a * y m| := by rw [hym]
        _ ≤ |(opF a y (m + 1) - q (m + 1)) + q (m + 1)| + |a * y m| := abs_add_le _ _
        _ ≤ (|opF a y (m + 1) - q (m + 1)| + |q (m + 1)|) + |a| * |y m| := by
          rw [abs_mul]
          linarith [abs_add_le (opF a y (m + 1) - q (m + 1)) (q (m + 1))]
        _ ≤ Real.sqrt B + |q (m + 1)| + |a| * R (m + 1) := by
          have ha_mul : |a| * |y m| ≤ |a| * R (m + 1) :=
            mul_le_mul_of_nonneg_left ihm (abs_nonneg a)
          linarith
        _ = R (m + 2) := by simp [R]
  let K : Set (Fin T → ℝ) := Set.univ.pi fun k ↦ Set.Icc (-(R (k.1 + 1))) (R (k.1 + 1))
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_nonempty : K.Nonempty := by
    refine ⟨fun _ ↦ 0, fun k _ ↦ ?_⟩
    exact ⟨neg_nonpos.mpr (hR_nonneg (k.1 + 1)), hR_nonneg (k.1 + 1)⟩
  let extSeq : (Fin T → ℝ) → ℕ → ℝ := fun yv k ↦ if hk : k < T then yv ⟨k, hk⟩ else 0
  let obj : (Fin T → ℝ) → ℝ := fun yv ↦
    l2NormSq T (fun k ↦ opF a (extSeq yv) k - q k) + c * l2NormSq T (opG lam (extSeq yv))
  have hext_cont : ∀ k : ℕ, Continuous (fun yv : Fin T → ℝ ↦ extSeq yv k) := by
    intro k
    by_cases hk : k < T
    · have hfn : (fun yv : Fin T → ℝ ↦ extSeq yv k) = fun yv ↦ yv ⟨k, hk⟩ := by
        ext yv
        simp [extSeq, hk]
      rw [hfn]
      exact continuous_apply (⟨k, hk⟩ : Fin T)
    · have hfn : (fun yv : Fin T → ℝ ↦ extSeq yv k) = fun _ ↦ 0 := by
        ext yv
        simp [extSeq, hk]
      rw [hfn]
      exact continuous_const
  have hshift_cont : ∀ k : ℕ, Continuous (fun yv : Fin T → ℝ ↦ shiftBackward (extSeq yv) k) := by
    intro k
    cases k with
    | zero =>
      simp only [shiftBackward_zero]
      exact continuous_const
    | succ m =>
      simp only [shiftBackward_succ]
      exact hext_cont m
  have hobj_cont : Continuous obj := by
    dsimp [obj]
    simp only [l2NormSq_def, opF_apply, opG_apply]
    refine Continuous.add ?_ (Continuous.mul continuous_const ?_)
    · have hsum1 : ∀ n : ℕ, Continuous (fun yv : Fin T → ℝ ↦
          ∑ k ∈ Finset.range n, (extSeq yv k - a * shiftBackward (extSeq yv) k - q k) ^ 2) := by
        intro n
        induction n with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          exact continuous_const
        | succ n ih =>
          simp only [Finset.sum_range_succ]
          exact ih.add
            ((((hext_cont n).sub (continuous_const.mul (hshift_cont n))).sub
              continuous_const).pow 2)
      exact hsum1 T
    · have hsum2 : ∀ n : ℕ, Continuous (fun yv : Fin T → ℝ ↦
          ∑ k ∈ Finset.range n, (shiftBackward (extSeq yv) k - lam * extSeq yv k) ^ 2) := by
        intro n
        induction n with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          exact continuous_const
        | succ n ih =>
          simp only [Finset.sum_range_succ]
          exact ih.add
            (((hshift_cont n).sub (continuous_const.mul (hext_cont n))).pow 2)
      exact hsum2 T
  have hobj_eq : ∀ y : ℕ → ℝ,
      obj (fun k : Fin T ↦ y k.1) =
        l2NormSq T (fun k ↦ opF a y k - q k) + c * l2NormSq T (opG lam y) := by
    intro y
    have hext_eq : ∀ k : ℕ, k < T → extSeq (fun i : Fin T ↦ y i.1) k = y k := by
      intro k hk
      simp [extSeq, hk]
    have hshift_eq : ∀ k : ℕ, k < T →
        shiftBackward (extSeq (fun i : Fin T ↦ y i.1)) k = shiftBackward y k := by
      intro k hk
      cases k with
      | zero => simp
      | succ m =>
        simp only [shiftBackward_succ]
        exact hext_eq m (Nat.lt_of_succ_lt hk)
    dsimp [obj]
    simp only [l2NormSq_def]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < T := Finset.mem_range.mp hk
      simp only [opF_apply, hext_eq k hk', hshift_eq k hk']
    · congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < T := Finset.mem_range.mp hk
      simp only [opG_apply, hext_eq k hk', hshift_eq k hk']
  obtain ⟨yvStar, _, hyStar_min⟩ := hK_compact.exists_isMinOn hK_nonempty hobj_cont.continuousOn
  have hy0_exists : ∃ y0 : ℕ → ℝ,
      l2NormSq T (fun k ↦ opF a y0 k - q k) + c * l2NormSq T (opG lam y0) < B := by
    have hne : { val : ℝ | ∃ y : ℕ → ℝ,
        val = l2NormSq T (fun k ↦ opF a y k - q k) + c * l2NormSq T (opG lam y) }.Nonempty :=
      ⟨_, ⟨fun _ ↦ 0, rfl⟩⟩
    obtain ⟨val, ⟨y0, rfl⟩, hval⟩ := exists_lt_of_csInf_lt hne (by
      rw [← energyFunctional_def]
      exact hJ_lt_B)
    exact ⟨y0, hval⟩
  obtain ⟨y0, hy0_lt⟩ := hy0_exists
  have hyStar_lt_B : obj yvStar < B := by
    have hy0_F : l2NormSq T (fun k ↦ opF a y0 k - q k) ≤ B := by
      have h0 : 0 ≤ c * l2NormSq T (opG lam y0) := mul_nonneg hc (l2NormSq_nonneg T _)
      linarith
    have hy0_mem : (fun k : Fin T ↦ y0 k.1) ∈ K := by
      intro k _
      exact abs_le.mp (hbound y0 hy0_F k.1 k.2)
    calc
      obj yvStar ≤ obj (fun k : Fin T ↦ y0 k.1) := hyStar_min hy0_mem
      _ = l2NormSq T (fun k ↦ opF a y0 k - q k) + c * l2NormSq T (opG lam y0) := hobj_eq y0
      _ < B := hy0_lt
  have hmin_all : ∀ y : ℕ → ℝ,
      obj yvStar ≤ l2NormSq T (fun k ↦ opF a y k - q k) + c * l2NormSq T (opG lam y) := by
    intro y
    by_cases hyB : l2NormSq T (fun k ↦ opF a y k - q k) + c * l2NormSq T (opG lam y) ≤ B
    · have hy_F : l2NormSq T (fun k ↦ opF a y k - q k) ≤ B := by
        have h0 : 0 ≤ c * l2NormSq T (opG lam y) := mul_nonneg hc (l2NormSq_nonneg T _)
        linarith
      have hy_mem : (fun k : Fin T ↦ y k.1) ∈ K := by
        intro k _
        exact abs_le.mp (hbound y hy_F k.1 k.2)
      calc
        obj yvStar ≤ obj (fun k : Fin T ↦ y k.1) := hyStar_min hy_mem
        _ = l2NormSq T (fun k ↦ opF a y k - q k) + c * l2NormSq T (opG lam y) := hobj_eq y
    · exact le_of_lt (lt_of_lt_of_le hyStar_lt_B (le_of_not_ge hyB))
  refine ⟨extSeq yvStar, le_antisymm (energyFunctional_le hc T q (extSeq yvStar)) ?_⟩
  rw [energyFunctional_def]
  exact le_csInf ⟨_, ⟨fun _ ↦ 0, rfl⟩⟩ fun val ⟨y, hy⟩ ↦ hy ▸ hmin_all y

/-! ### Sufficient Energy Certificate and Dual Lower Bound -/

private theorem commonGain_of_sep_gt {T : ℕ} {x y q : ℕ → ℝ} {delta : ℝ}
    (hy : y = fun k ↦ x (k + 1)) (hdelta : 0 ≤ delta)
    (hsep : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      delta ^ 2 * (T : ℝ) < l2NormSq T (fun k ↦ x k - lam * y k)) :
    HasCommonGain (consistentModels T q x delta) := by
  let lamStar : ℝ :=
    if l2NormSq T y = 0 then 0 else max (-1) (min 1 (innerProd T x y / l2NormSq T y))
  have hlamStar : lamStar ∈ Set.Icc (-1 : ℝ) 1 := by
    dsimp [lamStar]
    split_ifs with hy0
    · exact ⟨by norm_num, by norm_num⟩
    · refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let h : ℕ → ℝ := fun k ↦ x k - lamStar * y k
  have hh_sq : delta ^ 2 * (T : ℝ) < l2NormSq T h := hsep lamStar hlamStar
  have hh_pos : 0 < l2Norm T h := by
    rw [l2Norm_def]
    exact Real.sqrt_pos.mpr (lt_of_le_of_lt
      (mul_nonneg (sq_nonneg delta) (Nat.cast_nonneg T)) hh_sq)
  have hproj : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, (lam - lamStar) * innerProd T h y ≤ 0 := by
    intro lam hlam
    have hinner : innerProd T h y = innerProd T x y - lamStar * l2NormSq T y := by
      simp only [h, innerProd_sub_left, innerProd_smul_left, innerProd_self]
    rw [hinner]
    dsimp [lamStar]
    split_ifs with hy0
    · have hy_zero : ∀ k ∈ Finset.range T, y k = 0 := (l2NormSq_eq_zero_iff T y).mp hy0
      have hxy0 : innerProd T x y = 0 := by
        rw [innerProd_def]
        exact Finset.sum_eq_zero fun k hk ↦ by simp [hy_zero k hk]
      simp [hy0, hxy0]
    · have hypos : 0 < l2NormSq T y := lt_of_le_of_ne (l2NormSq_nonneg T y) (Ne.symm hy0)
      set r := innerProd T x y / l2NormSq T y
      have hr : innerProd T x y = r * l2NormSq T y := (div_mul_cancel₀ _ hy0).symm
      rw [hr]
      by_cases hlt : r < -1
      · have hmin : min 1 r = r := min_eq_right (by linarith)
        have hmax : max (-1) (min 1 r) = -1 := by rw [hmin]; exact max_eq_left hlt.le
        rw [hmax]
        have h1 : lam - -1 ≥ 0 := by linarith [hlam.1]
        have h2 : r * l2NormSq T y - -1 * l2NormSq T y < 0 := by nlinarith
        nlinarith
      · push Not at hlt
        by_cases hgt : 1 < r
        · have hmin : min 1 r = 1 := min_eq_left hgt.le
          have hmax : max (-1) (min 1 r) = 1 := by rw [hmin]; exact max_eq_right (by norm_num)
          rw [hmax]
          have h1 : lam - 1 ≤ 0 := by linarith [hlam.2]
          have h2 : r * l2NormSq T y - 1 * l2NormSq T y > 0 := by nlinarith
          nlinarith
        · push Not at hgt
          have hmin : min 1 r = r := min_eq_right hgt
          have hmax : max (-1) (min 1 r) = r := by rw [hmin]; exact max_eq_right hlt
          rw [hmax, sub_self, mul_zero]
  have habs_hy : |innerProd T h y| ≤ lamStar * innerProd T h y := by
    have hpos1 := hproj 1 ⟨by norm_num, le_rfl⟩
    have hneg1 := hproj (-1) ⟨le_rfl, by norm_num⟩
    rw [abs_le]
    constructor <;> linarith
  have hhx : l2NormSq T h + |innerProd T h y| ≤ innerProd T h x := by
    have hx_eq : x = fun k ↦ h k + lamStar * y k := by
      ext k; simp [h]
    calc
      l2NormSq T h + |innerProd T h y| ≤ l2NormSq T h + lamStar * innerProd T h y := by
        linarith
      _ = innerProd T h (fun k ↦ h k + lamStar * y k) := by
        rw [innerProd_add_right, innerProd_smul_right, innerProd_self]
      _ = innerProd T h x := by rw [← hx_eq]
  have hhx_pos : 0 < innerProd T h x := by
    have hsq_pos : 0 < l2NormSq T h :=
      lt_of_le_of_lt (mul_nonneg (sq_nonneg delta) (Nat.cast_nonneg T)) hh_sq
    linarith [abs_nonneg (innerProd T h y)]
  rw [hasCommonGain_def]
  refine ⟨innerProd T h q / innerProd T h x, fun p hp ↦ ?_⟩
  let e : ℕ → ℝ := fun k ↦ y k - p.1 * x k - p.2 * q k
  have he_eq : e = fun k ↦ x (k + 1) - p.1 * x k - p.2 * q k := by
    subst hy; rfl
  have he_norm : l2Norm T e ≤ delta * Real.sqrt T := by
    rw [he_eq]
    exact (mem_consistentModels_iff_l2Norm hdelta T q x p).mp hp
  have he_lt : l2Norm T e < l2Norm T h := by
    refine lt_of_le_of_lt he_norm ?_
    have h1 : (delta * Real.sqrt T) ^ 2 < (l2Norm T h) ^ 2 := by
      rw [l2Norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
      exact hh_sq
    nlinarith [mul_nonneg hdelta (Real.sqrt_nonneg T), l2Norm_nonneg T h]
  have hy_decomp : y = fun k ↦ p.1 * x k + p.2 * q k + e k := by
    ext k; simp only [e]; ring
  have hhy_eq : innerProd T h y =
      p.1 * innerProd T h x + p.2 * innerProd T h q + innerProd T h e := by
    conv_lhs => rw [hy_decomp]
    simp only [innerProd_add_right, innerProd_smul_right]
  have hmul_eq : (p.1 + p.2 * (innerProd T h q / innerProd T h x)) * innerProd T h x =
      innerProd T h y - innerProd T h e := by
    have hdiv : p.2 * (innerProd T h q / innerProd T h x) * innerProd T h x =
        p.2 * innerProd T h q := by
      rw [mul_assoc, div_mul_cancel₀ _ hhx_pos.ne']
    linarith
  have hcs : |innerProd T h e| < l2NormSq T h := by
    calc
      |innerProd T h e| ≤ l2Norm T h * l2Norm T e := abs_innerProd_le T h e
      _ < l2Norm T h * l2Norm T h := mul_lt_mul_of_pos_left he_lt hh_pos
      _ = l2NormSq T h := by rw [← sq, l2Norm_sq]
  rw [abs_lt]
  have habs_num : |innerProd T h y - innerProd T h e| < innerProd T h x := by
    calc
      |innerProd T h y - innerProd T h e| ≤ |innerProd T h y| + |innerProd T h e| :=
        abs_sub _ _
      _ < |innerProd T h y| + l2NormSq T h := by linarith
      _ ≤ innerProd T h x := by linarith
  rcases abs_lt.mp habs_num with ⟨hlow, hhigh⟩
  constructor
  · nlinarith
  · nlinarith

/-- Strict lower bound `J_{c,λ,T}(q) > (1 + c) δ² T` for all `|λ| ≤ 1` guarantees a common
stabilizing gain (`\eqref{eq:sufficient}`). -/
theorem sufficient_energy_certificate {a c delta : ℝ} {T : ℕ} {q : ℕ → ℝ}
    (hc : 0 < c) (hdelta : 0 ≤ delta) (hq : isBoundedInput 1 T q)
    (hJ : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      (1 + c) * delta ^ 2 * (T : ℝ) < energyFunctional a c lam T q) :
    IsSuccessfulInput .commonGain a 1 1 T q delta := by
  rw [isSuccessfulInput_def]
  refine ⟨hdelta, hq, fun w hw ↦ ?_⟩
  let x : ℕ → ℝ := scalarTrajectory a 1 q w
  let y : ℕ → ℝ := fun k ↦ x (k + 1)
  have hshift : shiftBackward y = x := by
    ext k
    cases k with
    | zero => simp [x]
    | succ k => simp [y]
  have hFw : (fun k ↦ opF a y k - q k) = w := by
    ext k
    simp only [opF_apply]
    rw [hshift]
    simp only [y, x, scalarTrajectory_succ]
    ring
  have hw_sq : l2NormSq T w ≤ delta ^ 2 * (T : ℝ) :=
    (isAdmissibleDisturbance_iff_sq hdelta T w).mp hw
  rw [levelProp_commonGain]
  refine commonGain_of_sep_gt rfl hdelta fun lam hlam ↦ ?_
  have hJlam := hJ lam hlam
  have hJle : energyFunctional a c lam T q ≤
      l2NormSq T (fun k ↦ opF a y k - q k) + c * l2NormSq T (opG lam y) :=
    energyFunctional_le hc.le T q y
  rw [hFw] at hJle
  have hG : opG lam y = fun k ↦ x k - lam * x (k + 1) := by
    ext k
    simp only [opG_apply]
    rw [hshift]
  rw [hG] at hJle
  nlinarith

theorem sufficient_energy_certificate_commonQuadratic {a c delta : ℝ} {T : ℕ} {q : ℕ → ℝ}
    (hc : 0 < c) (hdelta : 0 ≤ delta) (hq : isBoundedInput 1 T q)
    (hJ : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      (1 + c) * delta ^ 2 * (T : ℝ) < energyFunctional a c lam T q) :
    IsSuccessfulInput .commonQuadratic a 1 1 T q delta := by
  have hcert := sufficient_energy_certificate hc hdelta hq hJ
  rw [isSuccessfulInput_def] at hcert ⊢
  rcases hcert with ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun w hw ↦ ?_⟩
  have hcg := h3 w hw
  rw [levelProp_commonGain] at hcg
  rw [levelProp_commonQuadratic]
  exact (hasCommonQuadraticCert_iff_hasCommonGain _).mpr hcg

theorem sufficient_energy_certificate_individual {a c delta : ℝ} {T : ℕ} {q : ℕ → ℝ}
    (hc : 0 < c) (hdelta : 0 ≤ delta) (hq : isBoundedInput 1 T q)
    (hJ : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      (1 + c) * delta ^ 2 * (T : ℝ) < energyFunctional a c lam T q) :
    IsSuccessfulInput .individual a 1 1 T q delta := by
  have hcert := sufficient_energy_certificate hc hdelta hq hJ
  rw [isSuccessfulInput_def] at hcert ⊢
  rcases hcert with ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun w hw ↦ ?_⟩
  have hcg := h3 w hw
  rw [levelProp_commonGain] at hcg
  rw [levelProp_individual]
  exact hasCommonGain_imp_isIndividuallyStabilizable hcg

/-- Dual lower bound on `J_{c,λ,T}(q)` for any multiplier sequence `h` (`\eqref{eq:dual}`). -/
theorem dual_energy_lower_bound {a c lam : ℝ} (hc : 0 < c) (T : ℕ) (q h : ℕ → ℝ) :
    2 * innerProd T (opG lam q) h - l2NormSq T (opGAdj lam T h) -
      c⁻¹ * l2NormSq T (opFAdj a T h) ≤ energyFunctional a c lam T q := by
  rw [energyFunctional_def]
  refine le_csInf ⟨_, ⟨fun _ ↦ 0, rfl⟩⟩ ?_
  rintro val ⟨y, rfl⟩
  let v : ℕ → ℝ := fun k ↦ opF a y k - q k
  let e : ℕ → ℝ := opG lam y
  have hcomm_id : opF a e - opG lam v = opG lam q := by
    ext k
    have h1 : opF a (opG lam y) k = opG lam (opF a y) k :=
      congr_fun (opF_opG_comm a lam y) k
    have hshift_sub : shiftBackward (fun n ↦ opF a y n - q n) k =
        shiftBackward (opF a y) k - shiftBackward q k := by
      cases k <;> simp
    simp only [Pi.sub_apply, e, v, h1, opG_apply, hshift_sub]
    ring
  have hpair : innerProd T (opG lam q) h =
      innerProd T e (opFAdj a T h) - innerProd T v (opGAdj lam T h) := by
    rw [← hcomm_id, ← innerProd_opF_eq, ← innerProd_opG_eq]
    simp [innerProd_def, sub_mul, Finset.sum_sub_distrib]
  have hsq1 : 0 ≤ l2NormSq T (fun k ↦ v k + opGAdj lam T h k) := l2NormSq_nonneg T _
  have hsq2 : 0 ≤ l2NormSq T (fun k ↦ e k - c⁻¹ * opFAdj a T h k) := l2NormSq_nonneg T _
  rw [l2NormSq_add] at hsq1
  rw [l2NormSq_sub, innerProd_smul_right, l2NormSq_smul] at hsq2
  have hmul : 0 ≤ c * (l2NormSq T e - 2 * (c⁻¹ * innerProd T e (opFAdj a T h)) +
      c⁻¹ ^ 2 * l2NormSq T (opFAdj a T h)) := mul_nonneg hc.le hsq2
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  have hmul' : 0 ≤ c * l2NormSq T e - 2 * innerProd T e (opFAdj a T h) +
      c⁻¹ * l2NormSq T (opFAdj a T h) := by
    have hrew : c * (l2NormSq T e - 2 * (c⁻¹ * innerProd T e (opFAdj a T h)) +
        c⁻¹ ^ 2 * l2NormSq T (opFAdj a T h)) =
        c * l2NormSq T e - 2 * (c * c⁻¹) * innerProd T e (opFAdj a T h) +
          (c * c⁻¹) * c⁻¹ * l2NormSq T (opFAdj a T h) := by ring
    rw [hrew, hcc] at hmul
    linarith
  linarith

private theorem energyFunctional_two_const_one_ge (lam : ℝ) :
    (1 / 25 : ℝ) ≤ energyFunctional 0 1 lam 2 (fun _ ↦ 1) := by
  rw [energyFunctional_def]
  refine le_csInf ⟨_, ⟨fun _ ↦ 0, rfl⟩⟩ ?_
  rintro val ⟨y, rfl⟩
  have hexp :
      l2NormSq 2 (fun k ↦ opF 0 y k - 1) + 1 * l2NormSq 2 (opG lam y) =
        (y 0 - 1) ^ 2 + (y 1 - 1) ^ 2 + (lam * y 0) ^ 2 + (y 0 - lam * y 1) ^ 2 := by
    simp only [l2NormSq_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, opF_apply, opG_apply, shiftBackward_zero, shiftBackward_succ, zero_mul,
      sub_zero, one_mul]
    ring
  rw [hexp]
  by_contra hlt
  push Not at hlt
  have hy0_sq : (y 0 - 1) ^ 2 < 1 / 25 := by
    nlinarith [sq_nonneg (y 1 - 1), sq_nonneg (lam * y 0), sq_nonneg (y 0 - lam * y 1)]
  have hy1_sq : (y 1 - 1) ^ 2 < 1 / 25 := by
    nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (lam * y 0), sq_nonneg (y 0 - lam * y 1)]
  have hy0_lo : (4 / 5 : ℝ) < y 0 := by nlinarith
  have hy1_hi : y 1 < (6 / 5 : ℝ) := by nlinarith
  have hy1_lo : (4 / 5 : ℝ) < y 1 := by nlinarith
  by_cases hlam : (1 / 4 : ℝ) ≤ lam ^ 2
  · have hterm : (4 / 25 : ℝ) < (lam * y 0) ^ 2 := by
      have hy02 : (16 / 25 : ℝ) < y 0 ^ 2 := by nlinarith
      have hmul : lam ^ 2 * (16 / 25 : ℝ) ≤ lam ^ 2 * y 0 ^ 2 :=
        mul_le_mul_of_nonneg_left hy02.le (sq_nonneg lam)
      nlinarith
    nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1 - 1), sq_nonneg (y 0 - lam * y 1)]
  · push Not at hlam
    have hlam_bd : -(1 / 2 : ℝ) < lam ∧ lam < (1 / 2 : ℝ) := ⟨by nlinarith, by nlinarith⟩
    have hprod : lam * y 1 < (3 / 5 : ℝ) := by nlinarith
    have hdiff : (1 / 5 : ℝ) < y 0 - lam * y 1 := by linarith
    have hterm : (1 / 25 : ℝ) < (y 0 - lam * y 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1 - 1), sq_nonneg (lam * y 0)]

/-- Concrete non-degenerate witness for `sufficient_energy_certificate` at `T = 2`, `a = 0`,
`c = 1`, `q ≡ 1`, and `δ = 1 / 12`. -/
theorem sufficient_energy_certificate_nondegenerate_witness :
    isBoundedInput 1 2 (fun _ ↦ 1) ∧
      (∀ lam ∈ Set.Icc (-1 : ℝ) 1,
        (1 + (1 : ℝ)) * (1 / 12 : ℝ) ^ 2 * ((2 : ℕ) : ℝ) <
          energyFunctional 0 1 lam 2 (fun _ ↦ 1)) ∧
      IsSuccessfulInput .commonGain 0 1 1 2 (fun _ ↦ 1) (1 / 12) := by
  have hq : isBoundedInput 1 2 (fun _ ↦ 1) := by
    rw [isBoundedInput_def]
    intro k _
    norm_num
  have hJ : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      (1 + (1 : ℝ)) * (1 / 12 : ℝ) ^ 2 * ((2 : ℕ) : ℝ) <
        energyFunctional 0 1 lam 2 (fun _ ↦ 1) := by
    intro lam _
    have hge := energyFunctional_two_const_one_ge lam
    norm_num at hge ⊢
    linarith
  exact ⟨hq, hJ, sufficient_energy_certificate zero_lt_one (by norm_num) hq hJ⟩

/-- Concrete instantiation of `exists_minimizer_energyFunctional` at
`(a, c, λ, T, q) = (0, 1, 1 / 2, 2, fun _ ↦ 1)`. -/
theorem exists_minimizer_energyFunctional_witness :
    ∃ y : ℕ → ℝ,
      energyFunctional 0 1 (1 / 2) 2 (fun _ ↦ 1) =
        l2NormSq 2 (fun k ↦ opF 0 y k - 1) + 1 * l2NormSq 2 (opG (1 / 2) y) ∧
      (1 / 25 : ℝ) ≤ energyFunctional 0 1 (1 / 2) 2 (fun _ ↦ 1) := by
  obtain ⟨y, hy⟩ := exists_minimizer_energyFunctional (by norm_num : (0 : ℝ) ≤ 1) 2 (fun _ ↦ 1)
  exact ⟨y, hy, energyFunctional_two_const_one_ge (1 / 2)⟩

end Papers.arxiv_2609_39895
