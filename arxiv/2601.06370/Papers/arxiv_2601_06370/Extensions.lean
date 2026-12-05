module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hogancamp, Reuben Demirdjian, Daniel
   Gunlycke, "A Linear Combination of Unitaries Decomposition for the Laplace Operator",
   arXiv:2601.06370 (v1), https://arxiv.org/abs/2601.06370. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06370.PolynomialEncoding
public import Papers.arxiv_2601_06370.Decompositions
public import PaperLib.LinearAlgebra.QuantumInformation.IncrementCircuit

/-!
# Advection-Diffusion Extensions (Section 8)

Formalization of Section 8 (`thm4`, `thm5`) from Hogancamp, Demirdjian, and Gunlycke
(`arXiv:2601.06370v1`):
- 1D constant-coefficient advection-diffusion gradient `D_dir_eq` (`basic_grad_exp`), boundary
  stencil `L_dir_add_D_dir_mulVec_sub_boundary` (`L_alpha_Dir`), 7-term LCU
  `A_dir_add_sq_D_dir_lcu` (`intm_1`), and `theorem_4_const_advection` / `theorem_4_prose_variant`,
- 1D polynomial-coefficient advection-diffusion (`FD_poiss_var`) and `theorem_5_poly_advection`
  (`thm5`) with 1-ancilla gate and depth bounds.
-/

public section

namespace Papers.arxiv_2601_06370

open scoped BigOperators Matrix MatrixGroups InnerProductSpace

/-! ### 0. Dirty-Ancilla Circuit Interface and Gate-Count Helpers -/

/-- An `(n + 1)`-qubit elementary gate list `gs` implements `U` with a dirty ancilla at `n` if its
matrix representation equals `U ⊗ I_2` under the standard binary decomposition `2 ^ n * 2`. -/
def ImplementsWithAncilla {n : ℕ} (gs : List (QuantumInformation.ElementaryGate (n + 1)))
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  QuantumInformation.qubitOpToMatrix (QuantumInformation.elemCircuitUnitary gs).toLinearMap =
    Matrix.reindex (finCongr (Nat.pow_succ 2 n).symm)
      (finCongr (Nat.pow_succ 2 n).symm)
      (kronMat U (1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem ImplementsWithAncilla_def {n : ℕ} (gs : List (QuantumInformation.ElementaryGate (n + 1)))
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ImplementsWithAncilla gs U ↔
      QuantumInformation.qubitOpToMatrix
          (QuantumInformation.elemCircuitUnitary gs).toLinearMap =
        Matrix.reindex (finCongr (Nat.pow_succ 2 n).symm)
          (finCongr (Nat.pow_succ 2 n).symm)
          (kronMat U (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

private def GateBounded {n : ℕ} (gs : List (QuantumInformation.ElementaryGate (n + 1)))
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (h z x cx t d : ℕ) : Prop :=
  ImplementsWithAncilla gs U ∧
    QuantumInformation.elemCountH gs ≤ h ∧ QuantumInformation.elemCountZ gs ≤ z ∧
    QuantumInformation.elemCountX gs ≤ x ∧ QuantumInformation.elemCountCX gs ≤ cx ∧
    QuantumInformation.elemCountToffoli gs ≤ t ∧ QuantumInformation.elemCircuitDepth gs ≤ d

private lemma GateBounded.mono {n : ℕ} {gs : List (QuantumInformation.ElementaryGate (n + 1))}
    {U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {h₁ z₁ x₁ cx₁ t₁ d₁ h₂ z₂ x₂ cx₂ t₂ d₂ : ℕ}
    (g : GateBounded gs U h₁ z₁ x₁ cx₁ t₁ d₁) (hh : h₁ ≤ h₂) (hz : z₁ ≤ z₂) (hx : x₁ ≤ x₂)
    (hcx : cx₁ ≤ cx₂) (ht : t₁ ≤ t₂) (hd : d₁ ≤ d₂) : GateBounded gs U h₂ z₂ x₂ cx₂ t₂ d₂ :=
  ⟨g.1, g.2.1.trans hh, g.2.2.1.trans hz, g.2.2.2.1.trans hx,
    g.2.2.2.2.1.trans hcx, g.2.2.2.2.2.1.trans ht, g.2.2.2.2.2.2.trans hd⟩

private lemma GateBounded.append {n : ℕ}
    {gs₁ gs₂ : List (QuantumInformation.ElementaryGate (n + 1))}
    {U₁ U₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {h₁ z₁ x₁ cx₁ t₁ d₁ h₂ z₂ x₂ cx₂ t₂ d₂ : ℕ}
    (g₁ : GateBounded gs₁ U₁ h₁ z₁ x₁ cx₁ t₁ d₁) (g₂ : GateBounded gs₂ U₂ h₂ z₂ x₂ cx₂ t₂ d₂) :
    GateBounded (gs₁ ++ gs₂) (U₂ * U₁)
      (h₁ + h₂) (z₁ + z₂) (x₁ + x₂) (cx₁ + cx₂) (t₁ + t₂) (d₁ + d₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ImplementsWithAncilla_def, QuantumInformation.elemCircuitUnitary_append]
    change QuantumInformation.qubitOpToMatrix
        ((QuantumInformation.elemCircuitUnitary gs₂).toLinearMap ∘ₗ
          (QuantumInformation.elemCircuitUnitary gs₁).toLinearMap) = _
    rw [QuantumInformation.qubitOpToMatrix_comp, g₂.1, g₁.1]
    let e := finCongr (Nat.pow_succ 2 n).symm
    change Matrix.reindexRingEquiv ℂ e (kronMat U₂ 1) *
        Matrix.reindexRingEquiv ℂ e (kronMat U₁ 1) =
      Matrix.reindex e e (kronMat (U₂ * U₁) 1)
    rw [← map_mul (Matrix.reindexRingEquiv ℂ e)]
    exact congrArg (Matrix.reindex e e) (by rw [← kronMat_mul, mul_one])
  · rw [QuantumInformation.elemCountH_append]; exact Nat.add_le_add g₁.2.1 g₂.2.1
  · rw [QuantumInformation.elemCountZ_append]; exact Nat.add_le_add g₁.2.2.1 g₂.2.2.1
  · rw [QuantumInformation.elemCountX_append]; exact Nat.add_le_add g₁.2.2.2.1 g₂.2.2.2.1
  · rw [QuantumInformation.elemCountCX_append]; exact Nat.add_le_add g₁.2.2.2.2.1 g₂.2.2.2.2.1
  · rw [QuantumInformation.elemCountToffoli_append]
    exact Nat.add_le_add g₁.2.2.2.2.2.1 g₂.2.2.2.2.2.1
  · exact (QuantumInformation.elemCircuitDepth_append_le gs₁ gs₂).trans
      (Nat.add_le_add g₁.2.2.2.2.2.2 g₂.2.2.2.2.2.2)

private lemma GateBounded.nil (n : ℕ) : GateBounded ([] : List _) (pauliI n) 0 0 0 0 0 0 := by
  refine ⟨?_, by simp, by simp, by simp, by simp, by simp, by simp⟩
  rw [ImplementsWithAncilla_def, QuantumInformation.elemCircuitUnitary_nil]
  change QuantumInformation.qubitOpToMatrix LinearMap.id = _
  rw [QuantumInformation.qubitOpToMatrix_id, pauliI_def, kronMat_one_one]
  exact (Matrix.reindexRingEquiv ℂ (finCongr (Nat.pow_succ 2 n).symm)).map_one.symm

private def castSuccEmb' (n : ℕ) : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩

private lemma qubitIndexEquiv_succ_symm_comp {n : ℕ} (k : Fin (2 ^ (n + 1))) :
    ((QuantumInformation.qubitIndexEquiv (n + 1)).symm k ∘ castSuccEmb' n) =
      (QuantumInformation.qubitIndexEquiv n).symm
        ⟨k.1 / 2, Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ']; exact k.isLt)⟩ := by
  ext q; simp only [Function.comp_apply, castSuccEmb',
    QuantumInformation.qubitIndexEquiv_symm_testBit]
  change k.1.testBit (n + 1 - 1 - q.1) = _
  rw [show n + 1 - 1 - q.1 = (n - 1 - q.1) + 1 by omega, Nat.testBit_succ]

private lemma qubitIndexEquiv_succ_symm_last {n : ℕ} (k : Fin (2 ^ (n + 1))) :
    (QuantumInformation.qubitIndexEquiv (n + 1)).symm k (Fin.last n) = decide (k.1 % 2 = 1) := by
  rw [QuantumInformation.qubitIndexEquiv_symm_testBit, Fin.val_last, Nat.add_sub_cancel,
    Nat.sub_self, Nat.testBit_zero]

private lemma kron_one_reindex_apply {n : ℕ} (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (i j : Fin (2 ^ (n + 1))) :
    Matrix.reindex (finCongr (Nat.pow_succ 2 n).symm) (finCongr (Nat.pow_succ 2 n).symm)
        (kronMat M (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j =
      M ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ']; exact i.isLt)⟩
        ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ']; exact j.isLt)⟩ *
        (if i.1 % 2 = j.1 % 2 then 1 else 0) := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, kronMat_apply, Matrix.one_apply,
    finCongr_symm_apply, finCongr_symm_apply]
  congr 1
  simp only [Fin.ext_iff, Fin.coe_modNat, Fin.val_cast]

private lemma ImplementsWithAncilla.embed {n : ℕ} (gs : List (QuantumInformation.ElementaryGate n))
    {U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : QuantumInformation.qubitOpToMatrix (QuantumInformation.elemCircuitUnitary gs).toLinearMap =
      U) : ImplementsWithAncilla (QuantumInformation.embedElemCircuit (castSuccEmb' n) gs) U := by
  rw [ImplementsWithAncilla_def]; ext i j
  rw [QuantumInformation.qubitOpToMatrix_apply, kron_one_reindex_apply]
  change (QuantumInformation.elemCircuitUnitary (QuantumInformation.embedElemCircuit
      (castSuccEmb' n) gs) (QuantumInformation.ket
        ((QuantumInformation.qubitIndexEquiv (n + 1)).symm j))).ofLp
    ((QuantumInformation.qubitIndexEquiv (n + 1)).symm i) = _
  rw [QuantumInformation.elemCircuitUnitary_embedElemCircuit, qubitIndexEquiv_succ_symm_comp]
  by_cases hmod : i.1 % 2 = j.1 % 2
  · have hslice : QuantumInformation.restrictSlice (castSuccEmb' n)
        ((QuantumInformation.qubitIndexEquiv (n + 1)).symm i)
        (QuantumInformation.ket ((QuantumInformation.qubitIndexEquiv (n + 1)).symm j)) =
        QuantumInformation.ket ((QuantumInformation.qubitIndexEquiv n).symm
          ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ']; exact j.isLt)⟩) := by
      ext u; simp only [QuantumInformation.restrictSlice_apply, QuantumInformation.ket_apply]
      have hiff : Function.extend (castSuccEmb' n) u
          ((QuantumInformation.qubitIndexEquiv (n + 1)).symm i) =
          (QuantumInformation.qubitIndexEquiv (n + 1)).symm j ↔
          u = (QuantumInformation.qubitIndexEquiv n).symm
            ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ']; exact j.isLt)⟩ := by
        refine ⟨fun he ↦ funext fun q ↦ ?_, fun he ↦ ?_⟩
        · have hq := congrFun he (castSuccEmb' n q)
          rw [(castSuccEmb' n).injective.extend_apply] at hq
          exact hq.trans (congrFun (qubitIndexEquiv_succ_symm_comp j) q)
        · subst he; ext q; refine Fin.lastCases ?_ (fun q' ↦ ?_) q
          · rw [Function.extend_apply' _ _ _ (fun ⟨r, hr⟩ ↦ (Fin.castSucc_lt_last r).ne hr),
              qubitIndexEquiv_succ_symm_last, qubitIndexEquiv_succ_symm_last, hmod]
          · exact ((castSuccEmb' n).injective.extend_apply _ _ q').trans
              (congrFun (qubitIndexEquiv_succ_symm_comp j) q').symm
      simp [hiff]
    rw [hslice, ← QuantumInformation.inner_ket_left,
      show (QuantumInformation.elemCircuitUnitary gs) _ =
        (QuantumInformation.elemCircuitUnitary gs).toLinearMap _ from rfl,
      QuantumInformation.qubitOpToMatrix_ket_inner, h, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, ite_eq_left hmod, mul_one]
  · have hslice : QuantumInformation.restrictSlice (castSuccEmb' n)
        ((QuantumInformation.qubitIndexEquiv (n + 1)).symm i)
        (QuantumInformation.ket ((QuantumInformation.qubitIndexEquiv (n + 1)).symm j)) = 0 := by
      ext u; simp only [QuantumInformation.restrictSlice_apply, QuantumInformation.ket_apply,
        PiLp.zero_apply, ite_eq_right_iff]; intro he
      have hl := congrFun he (Fin.last n)
      rw [Function.extend_apply' _ _ _ (fun ⟨r, hr⟩ ↦ (Fin.castSucc_lt_last r).ne hr),
        qubitIndexEquiv_succ_symm_last, qubitIndexEquiv_succ_symm_last] at hl
      rcases Nat.mod_two_eq_zero_or_one i.1 with hi | hi <;>
        rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;> simp_all
    rw [hslice, map_zero, PiLp.zero_apply, ite_eq_right hmod, mul_zero]

private lemma ImplementsWithAncilla.of_ket_shift {n : ℕ}
    {gs : List (QuantumInformation.ElementaryGate (n + 1))} (d : ℕ)
    (hket : ∀ (k : Fin (2 ^ n)) (g : Bool),
      let x : Fin (n + 1) → Bool := fun q ↦
        if h : q.1 < n then (QuantumInformation.qubitIndexEquiv n).symm k ⟨q.1, h⟩ else g
      let k' : Fin (2 ^ n) := ⟨(k.1 + d) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
      QuantumInformation.elemCircuitUnitary gs (QuantumInformation.ket x) =
        QuantumInformation.ket fun q ↦
          if h : q.1 < n then (QuantumInformation.qubitIndexEquiv n).symm k' ⟨q.1, h⟩ else g)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hM : ∀ i j : Fin (2 ^ n), M i j = if i.1 = (j.1 + d) % 2 ^ n then 1 else 0) :
    ImplementsWithAncilla gs M := by
  rw [ImplementsWithAncilla_def]; ext i j
  rw [QuantumInformation.qubitOpToMatrix_apply, kron_one_reindex_apply, hM]
  let kj : Fin (2 ^ n) := ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ']; exact j.isLt)⟩
  let gj : Bool := decide (j.1 % 2 = 1)
  have hx : (QuantumInformation.qubitIndexEquiv (n + 1)).symm j = fun q ↦
      if h : q.1 < n then (QuantumInformation.qubitIndexEquiv n).symm kj ⟨q.1, h⟩ else gj := by
    ext q; split_ifs with h
    · exact congrFun (qubitIndexEquiv_succ_symm_comp j) ⟨q.1, h⟩
    · have hql : q = Fin.last n := Fin.ext (by rw [Fin.val_last]; have := q.isLt; omega)
      rw [hql, qubitIndexEquiv_succ_symm_last]
  change (QuantumInformation.elemCircuitUnitary gs (QuantumInformation.ket
      ((QuantumInformation.qubitIndexEquiv (n + 1)).symm j))).ofLp
      ((QuantumInformation.qubitIndexEquiv (n + 1)).symm i) = _
  rw [hx, hket kj gj, QuantumInformation.ket_apply]
  have hif : ((QuantumInformation.qubitIndexEquiv (n + 1)).symm i = fun q ↦
      if h : q.1 < n then (QuantumInformation.qubitIndexEquiv n).symm
        ⟨(kj.1 + d) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ ⟨q.1, h⟩ else gj) ↔
      (i.1 / 2 = (j.1 / 2 + d) % 2 ^ n ∧ i.1 % 2 = j.1 % 2) := by
    constructor
    · intro h
      have hdiv : (⟨i.1 / 2, Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ']; exact i.isLt)⟩ :
          Fin (2 ^ n)) = ⟨(kj.1 + d) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ := by
        apply (QuantumInformation.qubitIndexEquiv n).symm.injective
        ext q; have hq := congrFun h q.castSucc
        rw [dite_eq_left (by simp : q.castSucc.1 < n)] at hq
        exact (congrFun (qubitIndexEquiv_succ_symm_comp i) q).symm.trans hq
      refine ⟨congrArg Fin.val hdiv, ?_⟩
      have hl := congrFun h (Fin.last n)
      rw [dite_eq_right (by simp : ¬((Fin.last n).1 < n)), qubitIndexEquiv_succ_symm_last] at hl
      rcases Nat.mod_two_eq_zero_or_one i.1 with hi | hi <;>
        rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;> simp_all [gj]
    · rintro ⟨hd, hm⟩; ext q; split_ifs with h
      · have hci := congrFun (qubitIndexEquiv_succ_symm_comp i) ⟨q.1, h⟩
        dsimp [Function.comp, castSuccEmb'] at hci
        have hfin : (⟨i.1 / 2, Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ']; exact i.isLt)⟩ :
            Fin (2 ^ n)) = ⟨(kj.1 + d) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ :=
          Fin.ext hd
        rw [hci, hfin]
      · have hql : q = Fin.last n := Fin.ext (by rw [Fin.val_last]; have := q.isLt; omega)
        rw [hql, qubitIndexEquiv_succ_symm_last]; simp [gj, hm]
  by_cases h1 : i.1 / 2 = (j.1 / 2 + d) % 2 ^ n <;> by_cases h2 : i.1 % 2 = j.1 % 2
  · rw [ite_eq_left (hif.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, mul_one]
  · rw [ite_eq_right (fun h ↦ h2 (hif.mp h).2), ite_eq_right h2, mul_zero]
  · rw [ite_eq_right (fun h ↦ h1 (hif.mp h).1), ite_eq_right h1, zero_mul]
  · rw [ite_eq_right (fun h ↦ h1 (hif.mp h).1), ite_eq_right h1, zero_mul]

private lemma GateBounded.inc (n : ℕ) :
    GateBounded (QuantumInformation.incrementCircuit n) (incMat n)
      0 0 (300 * n + 4) (302 * n) (308 * n + 24) (308 * n + 31) := by
  refine ⟨ImplementsWithAncilla.of_ket_shift 1 (QuantumInformation.incrementCircuit_ket n) _
      (incMat_apply n),
    by simp [QuantumInformation.incrementCircuit_countH],
    by simp [QuantumInformation.incrementCircuit_countZ],
    (QuantumInformation.incrementCircuit_countX_le n).trans (by omega),
    (QuantumInformation.incrementCircuit_countCX_le n).trans (by omega),
    (QuantumInformation.incrementCircuit_countToffoli_le n).trans (by omega),
    (QuantumInformation.incrementCircuit_depth_le n).trans (by omega)⟩

private lemma GateBounded.dec (n : ℕ) :
    GateBounded (QuantumInformation.decrementCircuit n) (decMat n)
      0 0 (300 * n + 4) (302 * n) (308 * n + 24) (308 * n + 31) := by
  refine ⟨ImplementsWithAncilla.of_ket_shift (2 ^ n - 1) (QuantumInformation.decrementCircuit_ket n)
      _ (fun i j ↦ ?_),
    by simp [QuantumInformation.decrementCircuit_countH],
    by simp [QuantumInformation.decrementCircuit_countZ],
    (QuantumInformation.decrementCircuit_countX_le n).trans (by omega),
    (QuantumInformation.decrementCircuit_countCX_le n).trans (by omega),
    (QuantumInformation.decrementCircuit_countToffoli_le n).trans (by omega),
    (QuantumInformation.decrementCircuit_depth_le n).trans (by omega)⟩
  rw [decMat_apply]; have hi := i.isLt; have hj := j.isLt
  have hiff : j.1 = (i.1 + 1) % 2 ^ n ↔ i.1 = (j.1 + (2 ^ n - 1)) % 2 ^ n := by
    constructor <;> intro h <;>
      [rw [h, Nat.mod_add_mod, show i.1 + 1 + (2 ^ n - 1) = i.1 + 2 ^ n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi];
       rw [h, Nat.mod_add_mod, show j.1 + (2 ^ n - 1) + 1 = j.1 + 2 ^ n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]]
  simp only [hiff]

private lemma pauliZSubsetGates_impl (n : ℕ) (α : Finset (Fin n)) :
    GateBounded (QuantumInformation.embedElemCircuit (castSuccEmb' n) (α.toList.map .z))
      (pauliZSubset n α) 0 α.card 0 0 0 n := by
  let l := α.toList
  have hmat : QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemCircuitUnitary (l.map .z)).toLinearMap = pauliZSubset n α := by
    have hket : ∀ (xs : List (Fin n)) (x : Fin n → Bool),
        QuantumInformation.elemCircuitUnitary (xs.map .z) (QuantumInformation.ket x) =
          (xs.map fun q ↦ (QuantumInformation.bitSpin (x q) : ℂ)).prod •
            QuantumInformation.ket x := fun xs x ↦ by
      induction xs with | nil => simp | cons a t ih =>
        rw [List.map_cons, QuantumInformation.elemCircuitUnitary_cons,
          LinearIsometryEquiv.trans_apply, QuantumInformation.elemGateUnitary_z,
          QuantumInformation.pauliZLinearIsometryEquiv_ket, map_smul, ih, smul_smul, List.map_cons,
          List.prod_cons, mul_comm]
    have hpz : ∀ (s : Finset (Fin n)) (i j : Fin (2 ^ n)),
        pauliZSubset n s i j = if i = j then
          ∏ a ∈ s, (if ((QuantumInformation.qubitIndexEquiv n).symm j a) then (-1 : ℂ) else 1)
        else 0 := fun s i j ↦ by
      induction s using Finset.induction_on with
      | empty => simp [Matrix.one_apply]
      | @insert a s ha ih =>
        rw [← pauliZSite_mul_pauliZSubset_of_notMem ha, Matrix.mul_apply, Finset.sum_eq_single i]
        · rw [pauliZSite_apply, ih]
          have hbit : (QuantumInformation.qubitIndexEquiv n).symm i a =
              decide ((i.1 / 2 ^ (n - 1 - a.1)) % 2 = 1) := by
            rw [QuantumInformation.qubitIndexEquiv_symm_testBit, Nat.testBit_eq_decide_div_mod_eq]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte, Finset.prod_insert ha, hbit]
            rcases Nat.mod_two_eq_zero_or_one (i.1 / 2 ^ (n - 1 - a.1)) with h | h <;> simp [h]
          · simp [hij]
        · intro k _ hki; rw [pauliZSite_apply, ite_eq_right hki.symm, zero_mul]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
    ext i j; rw [QuantumInformation.qubitOpToMatrix_apply]
    change (QuantumInformation.elemCircuitUnitary (l.map .z)
        (QuantumInformation.ket ((QuantumInformation.qubitIndexEquiv n).symm j))).ofLp
      ((QuantumInformation.qubitIndexEquiv n).symm i) = _
    rw [hket, PiLp.smul_apply, smul_eq_mul, QuantumInformation.ket_apply]
    simp only [(QuantumInformation.qubitIndexEquiv n).symm.injective.eq_iff, hpz]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one]
      have hlist : ∀ (xs : List (Fin n)) (hnd : xs.Nodup) (f : Fin n → ℂ),
          (∏ x ∈ xs.toFinset, f x) = (xs.map f).prod := fun xs hnd f ↦ by
        induction xs with
        | nil => simp
        | cons a t ih =>
          rw [List.nodup_cons] at hnd
          rw [List.toFinset_cons, Finset.prod_insert (by simpa using hnd.1),
            List.map_cons, List.prod_cons, ih hnd.2]
      have htf : l.toFinset = α := by ext x; simp [l]
      rw [← htf, hlist l (Finset.nodup_toList α)]
      dsimp only [l]; congr 1; refine List.map_congr_left fun a _ ↦ ?_
      cases (QuantumInformation.qubitIndexEquiv n).symm i a <;>
        simp [QuantumInformation.bitSpin_false, QuantumInformation.bitSpin_true]
    · simp [hij]
  have hcnt : ∀ xs : List (Fin n),
      QuantumInformation.elemCountH (xs.map .z) = 0 ∧
      QuantumInformation.elemCountZ (xs.map .z) = xs.length ∧
      QuantumInformation.elemCountX (xs.map .z) = 0 ∧
      QuantumInformation.elemCountCX (xs.map .z) = 0 ∧
      QuantumInformation.elemCountToffoli (xs.map .z) = 0 := fun xs ↦ by
    induction xs with | nil => simp | cons _ _ ih => simp [ih]
  obtain ⟨cH, cZ, cX, cCX, cT⟩ := hcnt l
  have hlen : (l.map QuantumInformation.ElementaryGate.z).length ≤ n := by
    rw [List.length_map]; exact α.length_toList ▸ le_trans (Finset.card_le_univ α) (by simp)
  exact ⟨ImplementsWithAncilla.embed _ hmat,
    by rw [QuantumInformation.elemCountH_embedElemCircuit]; exact cH.le,
    by rw [QuantumInformation.elemCountZ_embedElemCircuit, cZ]; exact α.length_toList.le,
    by rw [QuantumInformation.elemCountX_embedElemCircuit]; exact cX.le,
    by rw [QuantumInformation.elemCountCX_embedElemCircuit]; exact cCX.le,
    by rw [QuantumInformation.elemCountToffoli_embedElemCircuit]; exact cT.le,
    (QuantumInformation.elemCircuitDepth_embedElemCircuit_le _ _).trans
      ((QuantumInformation.elemCircuitDepth_le_length _).trans hlen)⟩

private lemma idKronCkz_impl {n : ℕ} (hn : 2 ≤ n) :
    ∃ gs : List (QuantumInformation.ElementaryGate (n + 1)),
      GateBounded gs (idKronCkz n) 2 0 1 1 (8 * n + 24) (8 * n + 27) := by
  have hmat_of_ket : ∀ (gs : List (QuantumInformation.ElementaryGate (n + 1)))
      (h : ∀ x : Fin (n + 1) → Bool, QuantumInformation.elemCircuitUnitary gs
        (QuantumInformation.ket x) =
        (if (QuantumInformation.qubitIndexEquiv n
            (fun j ↦ x j.castSucc)).1 % 2 ^ (n - 1) + 1 = 2 ^ (n - 1) then (-1 : ℂ) else 1) •
          QuantumInformation.ket x),
      ImplementsWithAncilla gs (idKronCkz n) := fun gs h ↦ by
    rw [ImplementsWithAncilla_def]; ext i j
    rw [QuantumInformation.qubitOpToMatrix_apply, kron_one_reindex_apply]
    change (QuantumInformation.elemCircuitUnitary gs (QuantumInformation.ket
        ((QuantumInformation.qubitIndexEquiv (n + 1)).symm j))).ofLp
        ((QuantumInformation.qubitIndexEquiv (n + 1)).symm i) = _
    rw [h, PiLp.smul_apply, smul_eq_mul, QuantumInformation.ket_apply]
    simp only [(QuantumInformation.qubitIndexEquiv (n + 1)).symm.injective.eq_iff]
    have hcomp : QuantumInformation.qubitIndexEquiv n
        (fun q ↦ (QuantumInformation.qubitIndexEquiv (n + 1)).symm j q.castSucc) =
        ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ']; exact j.isLt)⟩ := by
      apply (QuantumInformation.qubitIndexEquiv n).symm.injective; ext q
      rw [Equiv.symm_apply_apply, QuantumInformation.qubitIndexEquiv_symm_testBit,
        QuantumInformation.qubitIndexEquiv_symm_testBit, Fin.val_castSucc,
        show n + 1 - 1 - q.1 = (n - 1 - q.1) + 1 by omega, Nat.testBit_succ]
    rw [hcomp, idKronCkz_apply (by omega : 1 ≤ n)]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : ¬(i.1 / 2 = j.1 / 2 ∧ i.1 % 2 = j.1 % 2) := by
        rintro ⟨hd, hm⟩; apply hij; ext
        have := Nat.div_add_mod i.1 2; have := Nat.div_add_mod j.1 2; omega
      rw [ite_eq_right hij, mul_zero]
      by_cases hdiv : i.1 / 2 = j.1 / 2
      · rw [ite_eq_right (show i.1 % 2 ≠ j.1 % 2 from fun h ↦ hne ⟨hdiv, h⟩), mul_zero]
      · rw [ite_eq_right (show (⟨i.1 / 2, _⟩ : Fin (2 ^ n)) ≠ ⟨j.1 / 2, _⟩ from
          Fin.ne_of_val_ne hdiv), zero_mul]
  by_cases hn3 : 3 ≤ n
  · let C : Finset (Fin (n + 1)) :=
      (Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1).image Fin.castSucc
    let t : Fin (n + 1) := ⟨n - 1, by omega⟩; let b : Fin (n + 1) := ⟨n, by omega⟩
    let gs := QuantumInformation.mczCircuit C t b
    have htC : t ∈ C := Finset.mem_image.mpr
      ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    have hbC : b ∉ C := fun h ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      have := congrArg Fin.val hj; dsimp [b] at this; have := j.isLt; omega
    have hcard : 2 ≤ C.card := by
      rw [Finset.card_image_of_injective _ (Fin.castSucc_injective n),
        show Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.1) = Finset.univ.erase ⟨0, by omega⟩ by
          ext j; simp [Fin.ext_iff]; omega,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
    have hZ : QuantumInformation.elemCountZ gs = 0 := by
      dsimp [gs]; rw [QuantumInformation.mczCircuit_def, ite_eq_right (by omega),
        QuantumInformation.elemCountZ_append, QuantumInformation.elemCountZ_append,
        QuantumInformation.elemCountZ_cons_h, QuantumInformation.elemCountZ_nil,
        (QuantumInformation.barencoSingleAncilla_counts (C.erase t) t b).2.1]
    have hlen : gs.length ≤ 8 * n + 27 := by
      rw [← QuantumInformation.elemCount_sum_eq_length]; dsimp [gs] at hZ ⊢
      have hH := QuantumInformation.mczCircuit_countH_le C t b
      have hX := QuantumInformation.mczCircuit_countX C t b
      have hCX := QuantumInformation.mczCircuit_countCX_le C t b
      have hT := QuantumInformation.mczCircuit_countToffoli_le C t b
      omega
    refine ⟨gs, hmat_of_ket gs fun x ↦ ?_, QuantumInformation.mczCircuit_countH_le _ _ _,
      by omega, by dsimp [gs]; rw [QuantumInformation.mczCircuit_countX]; omega,
      QuantumInformation.mczCircuit_countCX_le _ _ _,
      by dsimp [gs]; simpa [Nat.mul_add] using QuantumInformation.mczCircuit_countToffoli_le C t b,
      (QuantumInformation.elemCircuitDepth_le_length _).trans hlen⟩
    dsimp [gs]; rw [QuantumInformation.mczCircuit_elemCircuitUnitary htC (fun _ ↦ hbC),
      QuantumInformation.multiControlledZ_ket]
    congr 1; apply if_congr _ rfl rfl
    have hbit : ∀ j : Fin n, x j.castSucc = true ↔
        (QuantumInformation.qubitIndexEquiv n fun k ↦ x k.castSucc).1.testBit (n - 1 - j.1) =
          true := fun j ↦ by
      have htb := QuantumInformation.qubitIndexEquiv_symm_testBit n
        (QuantumInformation.qubitIndexEquiv n fun k ↦ x k.castSucc) j
      rw [Equiv.symm_apply_apply] at htb; rw [htb]
    have hmod : (∀ b < n - 1,
          (QuantumInformation.qubitIndexEquiv n fun k ↦ x k.castSucc).1.testBit b = true) ↔
        (QuantumInformation.qubitIndexEquiv n fun k ↦ x k.castSucc).1 % 2 ^ (n - 1) + 1 =
          2 ^ (n - 1) := by
      set v := (QuantumInformation.qubitIndexEquiv n fun k ↦ x k.castSucc).1
      have hlt := Nat.mod_lt v (Nat.two_pow_pos (n - 1))
      constructor
      · intro hb; have heq : v % 2 ^ (n - 1) = 2 ^ (n - 1) - 1 := by
          apply Nat.eq_of_testBit_eq; intro k; by_cases hk : k < n - 1
          · rw [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and, hb k hk,
              Nat.testBit_two_pow_sub_one, decide_eq_true hk]
          · have hpow : 2 ^ (n - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
            rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hpow),
              Nat.testBit_two_pow_sub_one, decide_eq_false hk]
        omega
      · intro heq k hk
        have ht := congrArg (fun m ↦ m.testBit k) (show v % 2 ^ (n - 1) = 2 ^ (n - 1) - 1 by omega)
        rwa [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and,
          Nat.testBit_two_pow_sub_one, decide_eq_true hk] at ht
    rw [← hmod]; constructor
    · intro hC b hb
      have hj := hC _ (Finset.mem_image.mpr ⟨⟨n - 1 - b, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩)
      rwa [hbit, show n - 1 - (n - 1 - b) = b by omega] at hj
    · intro hb c hc; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      have hj1 := (Finset.mem_filter.mp hj).2; rw [hbit]; exact hb _ (by omega)
  · have hn2 : n = 2 := by omega
    subst hn2; let t : Fin 3 := ⟨1, by decide⟩
    let gs : List (QuantumInformation.ElementaryGate 3) := [.h t, .x t, .h t]
    have hcH : QuantumInformation.elemCountH gs = 2 := by simp [gs]
    have hcZ : QuantumInformation.elemCountZ gs = 0 := by simp [gs]
    have hcX : QuantumInformation.elemCountX gs = 1 := by simp [gs]
    have hcCX : QuantumInformation.elemCountCX gs = 0 := by simp [gs]
    have hcT : QuantumInformation.elemCountToffoli gs = 0 := by simp [gs]
    refine ⟨gs, hmat_of_ket gs fun x ↦ ?_, by omega, by omega, by omega, by omega, by omega,
      (QuantumInformation.elemCircuitDepth_le_length _).trans (by simp [gs])⟩
    have hu : QuantumInformation.elemCircuitUnitary gs =
        QuantumInformation.pauliZLinearIsometryEquiv t := by
      dsimp [gs]; simp only [QuantumInformation.elemCircuitUnitary_cons,
        QuantumInformation.elemCircuitUnitary_nil, LinearIsometryEquiv.trans_refl,
        QuantumInformation.elemGateUnitary_h, QuantumInformation.elemGateUnitary_x]
      exact QuantumInformation.hadamardOp_trans_pauliXLinearIsometryEquiv_trans_hadamardOp t
    rw [hu, QuantumInformation.pauliZLinearIsometryEquiv_ket]
    have hx1 : x t = true ↔
        (QuantumInformation.qubitIndexEquiv 2 fun k ↦ x k.castSucc).1 % 2 ^ 1 + 1 = 2 ^ 1 := by
      have htb := QuantumInformation.qubitIndexEquiv_symm_testBit 2
        (QuantumInformation.qubitIndexEquiv 2 fun k ↦ x k.castSucc) ⟨1, by decide⟩
      rw [Equiv.symm_apply_apply] at htb
      have htb' : x t = ((QuantumInformation.qubitIndexEquiv 2 fun k ↦ x k.castSucc).1).testBit
          (2 - 1 - 1) := htb
      rw [htb', show 2 - 1 - 1 = 0 by decide, Nat.testBit_zero]
      cases Nat.mod_two_eq_zero_or_one
        (QuantumInformation.qubitIndexEquiv 2 fun k ↦ x k.castSucc).1 with
      | inl h => simp [h]
      | inr h => simp [h]
    cases hx : x t
    · have hne : ¬((QuantumInformation.qubitIndexEquiv 2 fun j ↦ x j.castSucc).1 % 2 ^ (2 - 1) +
          1 = 2 ^ (2 - 1)) := by intro h; exact absurd (hx1.mpr h) (by simp [hx])
      rw [ite_eq_right hne, QuantumInformation.bitSpin_false]; simp
    · have heq : (QuantumInformation.qubitIndexEquiv 2 fun j ↦ x j.castSucc).1 % 2 ^ (2 - 1) +
          1 = 2 ^ (2 - 1) := hx1.mp hx
      rw [ite_eq_left heq, QuantumInformation.bitSpin_true]; simp

private lemma xor_two_pow_div_local (x b : ℕ) : (x ^^^ 2 ^ b) / 2 ^ b = (x / 2 ^ b) ^^^ 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two_pow,
    Nat.testBit_two_pow, show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
  congr 1; simp only [decide_eq_decide]; omega

private lemma xor_two_pow_mod_local (x b : ℕ) : (x ^^^ 2 ^ b) % 2 ^ b = x % 2 ^ b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : i < b
  · simp [h, Nat.ne_of_gt h]
  · simp [h]

private lemma qubitIndexEquiv_flip_bit {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    (QuantumInformation.qubitIndexEquiv n (QuantumInformation.bitFlip t x)).1 =
      (QuantumInformation.qubitIndexEquiv n x).1 ^^^ 2 ^ (n - 1 - t.1) := by
  apply Nat.eq_of_testBit_eq; intro b; rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hb : b < n
  · have hq : n - 1 - (n - 1 - b) = b := by omega
    have h1 := QuantumInformation.qubitIndexEquiv_symm_testBit n
      (QuantumInformation.qubitIndexEquiv n (QuantumInformation.bitFlip t x)) ⟨n - 1 - b, by omega⟩
    have h2 := QuantumInformation.qubitIndexEquiv_symm_testBit n
      (QuantumInformation.qubitIndexEquiv n x) ⟨n - 1 - b, by omega⟩
    simp only [Equiv.symm_apply_apply, QuantumInformation.bitFlip_eval, hq] at h1 h2
    rw [← h1, ← h2]
    by_cases hbt : n - 1 - t.1 = b
    · subst hbt; simp [show (⟨n - 1 - (n - 1 - t.1), by omega⟩ : Fin n) = t from
        Fin.ext (by dsimp; omega)]
    · have hne : (⟨n - 1 - b, by omega⟩ : Fin n) ≠ t := Fin.ne_of_val_ne (by dsimp; omega)
      simp [hne, hbt]
  · have ha := (QuantumInformation.qubitIndexEquiv n (QuantumInformation.bitFlip t x)).isLt
    have hc := (QuantumInformation.qubitIndexEquiv n x).isLt
    have hpow : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hc hpow), decide_eq_false (by omega), Bool.false_xor]

private lemma firstX_impl {n : ℕ} (hn : 1 ≤ n) :
    GateBounded (QuantumInformation.embedElemCircuit (castSuccEmb' n) [.x ⟨0, hn⟩])
      (firstX n) 0 0 1 0 0 1 := by
  have hmat : QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemCircuitUnitary [.x ⟨0, hn⟩]).toLinearMap = firstX n := by
    ext i j; rw [QuantumInformation.qubitOpToMatrix_apply, firstX_apply, ite_eq_right (by omega)]
    change (QuantumInformation.elemCircuitUnitary [.x ⟨0, hn⟩]
        (QuantumInformation.ket ((QuantumInformation.qubitIndexEquiv n).symm j))).ofLp
      ((QuantumInformation.qubitIndexEquiv n).symm i) = _
    rw [QuantumInformation.elemCircuitUnitary_cons, QuantumInformation.elemCircuitUnitary_nil,
      LinearIsometryEquiv.trans_refl, QuantumInformation.elemGateUnitary_x,
      QuantumInformation.pauliXLinearIsometryEquiv_ket, QuantumInformation.ket_apply]
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with | zero => omega | succ m => simp [Nat.pow_succ']
    have hfl : (QuantumInformation.qubitIndexEquiv n (QuantumInformation.bitFlip ⟨0, hn⟩
        ((QuantumInformation.qubitIndexEquiv n).symm j))).1 = (j.1 + 2 ^ (n - 1)) % 2 ^ n := by
      rw [qubitIndexEquiv_flip_bit, Equiv.apply_symm_apply, Nat.sub_zero]
      have hj := j.isLt; have hm := xor_two_pow_mod_local j.1 (n - 1)
      have hd := xor_two_pow_div_local j.1 (n - 1); have hdj := Nat.div_add_mod j.1 (2 ^ (n - 1))
      have hdx := Nat.div_add_mod (j.1 ^^^ 2 ^ (n - 1)) (2 ^ (n - 1))
      have hdlt : j.1 / 2 ^ (n - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
      rcases Nat.lt_or_ge (j.1 / 2 ^ (n - 1)) 1 with h0 | h1
      · have hj0 : j.1 / 2 ^ (n - 1) = 0 := Nat.lt_one_iff.mp h0
        rw [hj0] at hd hdj; rw [hd, hm] at hdx
        have hlt1 : j.1 % 2 ^ (n - 1) + 2 ^ (n - 1) < 2 ^ n := by
          have := Nat.mod_lt j.1 (Nat.two_pow_pos (n - 1)); omega
        rw [← hdx, ← hdj, show (0 ^^^ 1 : ℕ) = 1 from rfl, mul_one, mul_zero, zero_add,
          Nat.mod_mod, add_comm (2 ^ (n - 1)), Nat.mod_eq_of_lt hlt1]
      · have hj1 : j.1 / 2 ^ (n - 1) = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hdlt) h1
        rw [hj1] at hd hdj; rw [hd, hm] at hdx
        have hlt2 : j.1 % 2 ^ (n - 1) < 2 ^ n :=
          Nat.lt_of_lt_of_le (Nat.mod_lt j.1 (Nat.two_pow_pos (n - 1))) (by omega)
        rw [← hdx, ← hdj, show (1 ^^^ 1 : ℕ) = 0 from rfl, mul_zero, mul_one, zero_add,
          Nat.add_mod_left, Nat.mod_mod,
          show 2 ^ (n - 1) + j.1 % 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n + j.1 % 2 ^ (n - 1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
    have hiff : ((QuantumInformation.qubitIndexEquiv n).symm i = QuantumInformation.bitFlip ⟨0, hn⟩
        ((QuantumInformation.qubitIndexEquiv n).symm j)) ↔
        (i.1 + 2 ^ (n - 1)) % 2 ^ n = j.1 := by
      rw [Equiv.symm_apply_eq, Fin.ext_iff, hfl]; have hi := i.isLt; have hj := j.isLt
      have hmod_add : ∀ x : ℕ, x < 2 ^ n →
          (x + 2 ^ (n - 1)) % 2 ^ n = if x < 2 ^ (n - 1) then x + 2 ^ (n - 1) else
            x - 2 ^ (n - 1) := fun x hx ↦ by
        by_cases h : x < 2 ^ (n - 1)
        · rw [ite_eq_left h, Nat.mod_eq_of_lt (by omega)]
        · rw [ite_eq_right h, show x + 2 ^ (n - 1) = 2 ^ n + (x - 2 ^ (n - 1)) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod_add i.1 hi, hmod_add j.1 hj]; split_ifs <;> omega
    by_cases h : (i.1 + 2 ^ (n - 1)) % 2 ^ n = j.1
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h]
  exact ⟨ImplementsWithAncilla.embed _ hmat, by simp, by simp, by simp, by simp, by simp,
    (QuantumInformation.elemCircuitDepth_embedElemCircuit_le _ _).trans
      ((QuantumInformation.elemCircuitDepth_le_length _).trans (by simp))⟩

private lemma bGates_impl {n : ℕ} (hn : 1 ≤ n) :
    let gs0 : List (QuantumInformation.ElementaryGate n) :=
      (List.finRange (n - 1)).reverse.map fun t ↦
        .cx ⟨0, hn⟩ ⟨t.1 + 1, by have := t.isLt; omega⟩ (Fin.ne_of_val_ne (by simp))
    GateBounded (QuantumInformation.embedElemCircuit (castSuccEmb' n) gs0)
      (bMat n) 0 0 0 (n - 1) 0 (n - 1) := by
  let cxg : Fin (n - 1) → QuantumInformation.ElementaryGate n := fun t ↦
    .cx ⟨0, hn⟩ ⟨t.1 + 1, by have := t.isLt; omega⟩ (Fin.ne_of_val_ne (by simp))
  have hcx : ∀ (c t : Fin n) (hc : c ≠ t), QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemGateUnitary (.cx c t hc)).toLinearMap = cnotMat n c t := by
    intro c t hc; ext i j; rw [QuantumInformation.qubitOpToMatrix_apply]
    change (QuantumInformation.elemGateUnitary (.cx c t hc)
        (QuantumInformation.ket ((QuantumInformation.qubitIndexEquiv n).symm j))).ofLp
      ((QuantumInformation.qubitIndexEquiv n).symm i) = _
    rw [QuantumInformation.elemGateUnitary_ket_of_isClassical (by simp),
      QuantumInformation.ket_apply, cnotMat_apply, ite_eq_right hc]
    simp only [Equiv.symm_apply_eq, QuantumInformation.elemGateEquiv_cx,
      QuantumInformation.qubitIndexEquiv_symm_testBit]
    by_cases hbit : j.1.testBit (n - 1 - c.1)
    · simp only [hbit, ↓reduceIte, Fin.ext_iff, qubitIndexEquiv_flip_bit, Equiv.apply_symm_apply]
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff, Equiv.apply_symm_apply]
  have hfold : ∀ l : List (Fin (n - 1)), QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemCircuitUnitary (l.reverse.map cxg)).toLinearMap =
      l.foldl (fun acc t ↦ acc * cnotMat n ⟨0, hn⟩ ⟨t.1 + 1, by have := t.isLt; omega⟩) 1 := by
    intro l; induction l using List.reverseRecOn with
    | nil => simp [QuantumInformation.qubitOpToMatrix_id]
    | append_singleton l t ih =>
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
        QuantumInformation.elemCircuitUnitary_cons]
      change QuantumInformation.qubitOpToMatrix
        ((QuantumInformation.elemCircuitUnitary (l.reverse.map cxg)).toLinearMap ∘ₗ
          (QuantumInformation.elemGateUnitary (cxg t)).toLinearMap) = _
      rw [QuantumInformation.qubitOpToMatrix_comp, ih, List.foldl_concat, hcx]
  have hcnt : ∀ l : List (Fin (n - 1)),
      QuantumInformation.elemCountH (l.map cxg) = 0 ∧
      QuantumInformation.elemCountZ (l.map cxg) = 0 ∧
      QuantumInformation.elemCountX (l.map cxg) = 0 ∧
      QuantumInformation.elemCountCX (l.map cxg) = l.length ∧
      QuantumInformation.elemCountToffoli (l.map cxg) = 0 := fun l ↦ by
    induction l with | nil => simp | cons _ _ ih => simp [cxg, ih]
  obtain ⟨cH, cZ, cX, cCX, cT⟩ := hcnt (List.finRange (n - 1)).reverse
  have hlen : ((List.finRange (n - 1)).reverse.map cxg).length ≤ n - 1 := by simp
  refine ⟨ImplementsWithAncilla.embed _ (by rw [bMat_def]; exact hfold _),
    by rw [QuantumInformation.elemCountH_embedElemCircuit]; exact cH.le,
    by rw [QuantumInformation.elemCountZ_embedElemCircuit]; exact cZ.le,
    by rw [QuantumInformation.elemCountX_embedElemCircuit]; exact cX.le,
    by rw [QuantumInformation.elemCountCX_embedElemCircuit, cCX]; simp,
    by rw [QuantumInformation.elemCountToffoli_embedElemCircuit]; exact cT.le,
    (QuantumInformation.elemCircuitDepth_embedElemCircuit_le _ _).trans
      ((QuantumInformation.elemCircuitDepth_le_length _).trans hlen)⟩

private lemma pauliX_impl (n : ℕ) :
    GateBounded (QuantumInformation.embedElemCircuit (castSuccEmb' n) ((List.finRange n).map .x))
      (pauliX n) 0 0 n 0 0 n := by
  have hmat : QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemCircuitUnitary ((List.finRange n).map .x)).toLinearMap =
      pauliX n := by
    have hcl : QuantumInformation.elemCircuitIsClassical ((List.finRange n).map .x) := by
      rw [QuantumInformation.elemCircuitIsClassical_iff_countH_countZ]
      have : ∀ l : List (Fin n),
          QuantumInformation.elemCountH (l.map QuantumInformation.ElementaryGate.x) = 0 ∧
          QuantumInformation.elemCountZ (l.map QuantumInformation.ElementaryGate.x) = 0 :=
        fun l ↦ by induction l with | nil => simp | cons _ _ ih => simp [ih]
      exact this _
    ext i j; rw [QuantumInformation.qubitOpToMatrix_apply, pauliX_apply]
    change (QuantumInformation.elemCircuitUnitary ((List.finRange n).map .x)
        (QuantumInformation.ket ((QuantumInformation.qubitIndexEquiv n).symm j))).ofLp
      ((QuantumInformation.qubitIndexEquiv n).symm i) = _
    rw [QuantumInformation.elemCircuitUnitary_ket_of_isClassical hcl, QuantumInformation.ket_apply]
    have heq : ∀ (l : List (Fin n)) (_ : l.Nodup) (y : Fin n → Bool),
        QuantumInformation.elemCircuitEquiv (l.map .x) y =
          fun q ↦ if q ∈ l then !y q else y q := fun l hl y ↦ by
      induction l generalizing y with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hl
        simp only [List.map_cons, QuantumInformation.elemCircuitEquiv_cons, Equiv.trans_apply,
          QuantumInformation.elemGateEquiv_x, ih hl.2]
        ext q; by_cases hqa : q = a
        · subst hqa; simp [hl.1, QuantumInformation.bitFlip_same]
        · simp [hqa, QuantumInformation.bitFlip_ne _ hqa]
    have hnot : (QuantumInformation.qubitIndexEquiv n (fun q ↦
        !((QuantumInformation.qubitIndexEquiv n).symm j q))).1 = 2 ^ n - 1 - j.1 := by
      let y := (QuantumInformation.qubitIndexEquiv n).symm j
      have hyj : (QuantumInformation.qubitIndexEquiv n y).1 = j.1 :=
        congrArg Fin.val (Equiv.apply_symm_apply _ j)
      have hsum_pow : ∀ m : ℕ, ∑ k : Fin m, 2 ^ (m - 1 - k.1) = 2 ^ m - 1 := fun m ↦ by
        rw [Fintype.sum_equiv Fin.revPerm _ (fun k : Fin m ↦ 2 ^ k.1)
          (fun k ↦ by simp [Fin.rev, show m - 1 - k.1 = m - (k.1 + 1) by omega])]
        induction m with
        | zero => simp
        | succ r ihr =>
          rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
          rw [ihr, pow_succ']; have := Nat.one_le_two_pow (n := r); omega
      have hsum : (QuantumInformation.qubitIndexEquiv n fun q ↦ !y q).1 +
          (QuantumInformation.qubitIndexEquiv n y).1 = 2 ^ n - 1 := by
        rw [QuantumInformation.qubitIndexEquiv_def, QuantumInformation.qubitIndexEquiv_def,
          ← Finset.sum_add_distrib]
        have h1 : (∑ k : Fin n, ((if !y k then 2 ^ (n - 1 - k.1) else 0) +
            (if y k then 2 ^ (n - 1 - k.1) else 0))) = ∑ k : Fin n, 2 ^ (n - 1 - k.1) :=
          Finset.sum_congr rfl fun k _ ↦ by cases y k <;> simp
        rw [h1, hsum_pow n]
      change (QuantumInformation.qubitIndexEquiv n fun q ↦ !y q).1 = 2 ^ n - 1 - j.1
      rw [hyj] at hsum; omega
    have hflip : (QuantumInformation.qubitIndexEquiv n
        (QuantumInformation.elemCircuitEquiv ((List.finRange n).map .x)
          ((QuantumInformation.qubitIndexEquiv n).symm j))).1 = 2 ^ n - 1 - j.1 := by
      rw [heq _ (List.nodup_finRange n)]; simpa [List.mem_finRange] using hnot
    have hi := i.isLt; have hj := j.isLt
    have hiff : ((QuantumInformation.qubitIndexEquiv n).symm i =
        QuantumInformation.elemCircuitEquiv ((List.finRange n).map .x)
          ((QuantumInformation.qubitIndexEquiv n).symm j)) ↔
        i.1 + j.1 + 1 = 2 ^ n := by
      rw [Equiv.symm_apply_eq, Fin.ext_iff, hflip]; omega
    simp only [hiff]
  have hcnt : ∀ l : List (Fin n),
      QuantumInformation.elemCountH (l.map .x) = 0 ∧
      QuantumInformation.elemCountZ (l.map .x) = 0 ∧
      QuantumInformation.elemCountX (l.map .x) = l.length ∧
      QuantumInformation.elemCountCX (l.map .x) = 0 ∧
      QuantumInformation.elemCountToffoli (l.map .x) = 0 := fun l ↦ by
    induction l with | nil => simp | cons _ _ ih => simp [ih]
  obtain ⟨a, b, c, d, e⟩ := hcnt (List.finRange n)
  exact ⟨ImplementsWithAncilla.embed _ hmat, by simp [a], by simp [b], by simp [c],
    by simp [d], by simp [e], (QuantumInformation.elemCircuitDepth_embedElemCircuit_le _ _).trans
      ((QuantumInformation.elemCircuitDepth_le_length _).trans (by simp))⟩

private lemma cMinus_circuit_impl {n : ℕ} (hn : 1 ≤ n) :
    ∃ (sgn : ℝ) (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (gs : List (QuantumInformation.ElementaryGate (n + 1))),
      (sgn = 1 ∨ sgn = -1) ∧ (sgn : ℂ) • U = cMinusMat n ∧
      U ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ ∧
      GateBounded gs U 2 0 (4 + n) (2 * n) (8 * n + 24) (10 * n + 28) := by
  by_cases hn2 : 2 ≤ n
  · obtain ⟨gsId, hId⟩ := idKronCkz_impl hn2
    have hcomp := ((((firstX_impl hn).append (bGates_impl hn)).append hId).append
      (firstX_impl hn)).append (bGates_impl hn) |>.append (firstX_impl hn)
    have hmat : firstX n * (bMat n * (firstX n * (idKronCkz n * (bMat n * firstX n)))) =
        -cMinusMat n := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        neg_cMinusMat_eq hn]
    rw [hmat] at hcomp
    have hU : -cMinusMat n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg,
        neg_mul_neg]
      exact Matrix.mem_unitaryGroup_iff.mp (cMinusMat_mem_unitaryGroup n)
    exact ⟨-1, -cMinusMat n, _, Or.inr rfl, by simp, hU,
      hcomp.mono (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · have hn1 : n = 1 := by omega
    subst hn1
    have hc1 : cMinusMat 1 = pauliX 1 := by
      ext i j; simp only [cMinusMat_apply, pauliX_apply]; have hi := i.isLt; have hj := j.isLt
      by_cases hsum : i.1 + j.1 + 1 = 2 ^ 1
      · have hor : i.1 = 0 ∨ i.1 + 1 = 2 ^ 1 := by omega
        rw [ite_eq_left hsum, ite_eq_left hsum, ite_eq_left hor]
      · rw [ite_eq_right hsum, ite_eq_right hsum]
    exact ⟨1, pauliX 1, _, Or.inl rfl, by rw [hc1]; simp, pauliX_mem_unitaryGroup 1,
      (pauliX_impl 1).mono (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩

/-! ### 1. Constant-Coefficient Advection-Diffusion (Section 8.1, `thm4`) -/

/-- Exact decomposition $D_n = \frac{1}{2 h_1}(S_n^\dagger - S_n + (I^{\otimes n-1} \otimes Z) C_n)$
(Eq. `basic_grad_exp`). -/
theorem D_dir_eq {n : ℕ} (hn : 1 ≤ n) :
    D_dir n = ((1 / (2 * hDir n) : ℝ) : ℂ) • (decMat n - incMat n + lastZ n * cMat n) := by
  have hn0 : n ≠ 0 := by omega
  have h2 : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  ext i j; have hi := i.isLt; have hj := j.isLt
  rw [D_dir_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply,
    decMat_apply, incMat_apply]
  have hlzc : (lastZ n * cMat n) i j =
      if (i.1 = 0 ∧ j.1 + 1 = 2 ^ n) ∨ (i.1 + 1 = 2 ^ n ∧ j.1 = 0) then
        (if i.1 % 2 = 1 then -1 else 1) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [lastZ_apply, ite_eq_right hn0, ite_eq_left rfl, cMat_apply]; split_ifs <;> ring
    · intro k _ hki; rw [lastZ_apply, ite_eq_right hn0, ite_eq_right hki.symm, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hmod : ∀ a b : Fin (2 ^ n),
      (a.1 = (b.1 + 1) % 2 ^ n) ↔ (b.1 + 1 = a.1 ∨ (b.1 + 1 = 2 ^ n ∧ a.1 = 0)) := fun a b ↦ by
    have := a.isLt; have := b.isLt
    by_cases h : b.1 + 1 = 2 ^ n
    · rw [show (b.1 + 1) % 2 ^ n = 0 by rw [h, Nat.mod_self]]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hlast_par : (2 ^ n - 1) % 2 = 1 := by
    have : 2 ∣ 2 ^ n := ⟨2 ^ (n - 1), by
      cases n with | zero => omega | succ m => simp [Nat.pow_succ']⟩; omega
  simp_rw [hlzc, hmod j i, hmod i j]; congr 1
  by_cases hc1 : i.1 = 0 ∧ j.1 + 1 = 2 ^ n
  · have hni : ¬(j.1 + 1 = i.1) := by omega
    have him : ¬(i.1 % 2 = 1) := by omega
    rw [ite_eq_right hni, ite_eq_left (Or.inr hc1.symm), ite_eq_left (Or.inl hc1),
      ite_eq_right him]
    by_cases h1 : i.1 + 1 = j.1
    · rw [ite_eq_left h1, ite_eq_left (Or.inl h1)]; norm_num
    · rw [ite_eq_right h1, ite_eq_right (by rintro (h | h) <;> omega)]; norm_num
  · by_cases hc2 : i.1 + 1 = 2 ^ n ∧ j.1 = 0
    · have hnd : ¬(i.1 + 1 = j.1) := by omega
      have him : i.1 % 2 = 1 := by rw [show i.1 = 2 ^ n - 1 by omega]; exact hlast_par
      rw [ite_eq_right hnd, ite_eq_left (Or.inr hc2), ite_eq_left (Or.inr hc2), ite_eq_left him]
      by_cases h1 : j.1 + 1 = i.1
      · rw [ite_eq_left h1, ite_eq_left (Or.inl h1)]; norm_num
      · rw [ite_eq_right h1, ite_eq_right (by rintro (h | h) <;> omega)]; norm_num
    · have hdec : (i.1 + 1 = j.1 ∨ i.1 + 1 = 2 ^ n ∧ j.1 = 0) ↔ i.1 + 1 = j.1 :=
        ⟨fun h ↦ h.elim id (fun h' ↦ False.elim (hc2 h')), Or.inl⟩
      have hinc : (j.1 + 1 = i.1 ∨ j.1 + 1 = 2 ^ n ∧ i.1 = 0) ↔ j.1 + 1 = i.1 :=
        ⟨fun h ↦ h.elim id (fun h' ↦ False.elim (hc1 ⟨h'.2, h'.1⟩)), Or.inl⟩
      have hnotc : ¬((i.1 = 0 ∧ j.1 + 1 = 2 ^ n) ∨ (i.1 + 1 = 2 ^ n ∧ j.1 = 0)) := by
        rintro (h | h) <;> [exact hc1 h; exact hc2 h]
      simp_rw [hdec, hinc]
      rw [ite_eq_right hnotc]
      split_ifs <;> first | omega | norm_num

/-- Boundary forcing vector $\tilde{B}_1$ for constant-coefficient advection-diffusion
(Eq. `L_alpha_Dir`). -/
noncomputable def dirAdvectionBVec (n : ℕ) (a b p : ℝ) : Fin (2 ^ n) → ℂ :=
  fun i ↦
    (if i.1 = 0 then ((a * (p * hDir n - 2) / (2 * hDir n ^ 2) : ℝ) : ℂ) else 0) +
      (if i.1 + 1 = 2 ^ n then ((-b * (p * hDir n + 2) / (2 * hDir n ^ 2) : ℝ) : ℂ) else 0)

theorem dirAdvectionBVec_def (n : ℕ) (a b p : ℝ) :
    dirAdvectionBVec n a b p = fun i ↦
      (if i.1 = 0 then ((a * (p * hDir n - 2) / (2 * hDir n ^ 2) : ℝ) : ℂ) else 0) +
        (if i.1 + 1 = 2 ^ n then ((-b * (p * hDir n + 2) / (2 * hDir n ^ 2) : ℝ) : ℂ) else 0) := by
  rfl

@[simp, grind =] theorem dirAdvectionBVec_apply (n : ℕ) (a b p : ℝ) (i : Fin (2 ^ n)) :
    dirAdvectionBVec n a b p i =
      (if i.1 = 0 then ((a * (p * hDir n - 2) / (2 * hDir n ^ 2) : ℝ) : ℂ) else 0) +
        (if i.1 + 1 = 2 ^ n then ((-b * (p * hDir n + 2) / (2 * hDir n ^ 2) : ℝ) : ℂ) else 0) := by
  rfl

private lemma D_dir_mulVec_apply {n : ℕ} (hn : 1 ≤ n) (u : ℝ → ℝ) (i : Fin (2 ^ n)) :
    let uVec : Fin (2 ^ n) → ℂ := fun j ↦ Complex.ofReal (u (((j.1 + 1 : ℕ) : ℝ) * hDir n))
    (D_dir n *ᵥ uVec) i =
      Complex.ofReal ((u (((i.1 + 2 : ℕ) : ℝ) * hDir n) - u ((i.1 : ℝ) * hDir n)) / (2 * hDir n)) +
        (if i.1 = 0 then ((u 0 / (2 * hDir n) : ℝ) : ℂ) else 0) +
        (if i.1 + 1 = 2 ^ n then ((-u 1 / (2 * hDir n) : ℝ) : ℂ) else 0) := by
  intro uVec; have hpow := Nat.two_pow_pos n; have hi := i.isLt
  have h2 : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hh1 : ((2 ^ n + 1 : ℕ) : ℝ) * hDir n = 1 := by
    rw [hDir_def]; push_cast; have : (0 : ℝ) < (2 : ℝ) ^ n + 1 := by positivity
    field_simp
  rw [Matrix.mulVec, dotProduct]; by_cases hi0 : i.1 = 0
  · let j1 : Fin (2 ^ n) := ⟨1, h2⟩
    rw [Finset.sum_eq_single j1 _ (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
    · rw [D_dir_apply, ite_eq_left (by dsimp [j1]; omega), mul_one,
        ite_eq_left hi0, ite_eq_right (by omega : ¬(i.1 + 1 = 2 ^ n)), add_zero]
      dsimp [uVec, j1]; rw [show i.1 + 2 = 2 by omega, hi0, Nat.cast_zero, zero_mul]
      push_cast; ring
    · intro j _ hne
      have h1 : j.1 ≠ 1 := fun h ↦ hne (Fin.ext h)
      rw [D_dir_apply, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, zero_mul]
  · by_cases hil : i.1 + 1 = 2 ^ n
    · have hp1 : 2 ^ n - 2 < 2 ^ n := Nat.sub_lt hpow (by decide)
      let jp : Fin (2 ^ n) := ⟨2 ^ n - 2, hp1⟩
      rw [Finset.sum_eq_single jp _ (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
      · rw [D_dir_apply, ite_eq_right (by dsimp [jp]; omega),
          ite_eq_left (by dsimp [jp]; omega), ite_eq_right hi0, ite_eq_left hil]
        have heq2 : ((i.1 + 2 : ℕ) : ℝ) * hDir n = 1 := by
          rw [show i.1 + 2 = 2 ^ n + 1 by omega]; exact hh1
        dsimp [uVec, jp]; rw [heq2, show (2 ^ n - 2 : ℕ) + 1 = i.1 by omega]; push_cast; ring
      · intro j _ hne
        have h1 : j.1 ≠ 2 ^ n - 2 := fun h ↦ hne (Fin.ext h)
        rw [D_dir_apply, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, zero_mul]
    · have hm1_lt : i.1 - 1 < 2 ^ n := by omega
      have hp1_lt : i.1 + 1 < 2 ^ n := by omega
      let j1 : Fin (2 ^ n) := ⟨i.1 - 1, hm1_lt⟩
      let j2 : Fin (2 ^ n) := ⟨i.1 + 1, hp1_lt⟩
      have hj12 : j1 ≠ j2 := Fin.ne_of_val_ne (by dsimp [j1, j2]; omega)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j1),
        ← Finset.add_sum_erase (Finset.univ.erase j1) _
          (Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_univ j2⟩)]
      have hrem : ∑ j ∈ (Finset.univ.erase j1).erase j2, D_dir n i j * uVec j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_erase, Finset.mem_erase] at hj
          have h1 : j.1 ≠ i.1 - 1 := fun h ↦ hj.2.1 (Fin.ext h)
          have h2' : j.1 ≠ i.1 + 1 := fun h ↦ hj.1 (Fin.ext h)
          rw [D_dir_apply, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, zero_mul]
      rw [hrem, add_zero, D_dir_apply, D_dir_apply,
        ite_eq_right (show ¬(i.1 + 1 = j1.1) by dsimp [j1]; omega),
        ite_eq_left (show j1.1 + 1 = i.1 by dsimp [j1]; omega),
        ite_eq_left (rfl : i.1 + 1 = j2.1),
        ite_eq_right hi0, ite_eq_right hil]
      dsimp [uVec, j1, j2]; rw [show i.1 - 1 + 1 = i.1 by omega, show i.1 + 1 + 1 =
        i.1 + 2 by omega]
      push_cast; ring

/-- Second-order finite-difference stencil for $(L_{n,1} + p D_n)\mathbf{u} - \tilde{B}_1$
(Eq. `L_alpha_Dir`). -/
theorem L_dir_add_D_dir_mulVec_sub_boundary {n : ℕ} (hn : 1 ≤ n) (u : ℝ → ℝ) (p : ℝ)
    (i : Fin (2 ^ n)) :
    let uVec : Fin (2 ^ n) → ℂ := fun j ↦ Complex.ofReal (u (((j.1 + 1 : ℕ) : ℝ) * hDir n))
    ((L_dir n + (p : ℂ) • D_dir n) *ᵥ uVec) i - dirAdvectionBVec n (u 0) (u 1) p i =
      Complex.ofReal ((u ((i.1 : ℝ) * hDir n) - 2 * u (((i.1 + 1 : ℕ) : ℝ) * hDir n) +
        u (((i.1 + 2 : ℕ) : ℝ) * hDir n)) / hDir n ^ 2 +
        p * (u (((i.1 + 2 : ℕ) : ℝ) * hDir n) - u ((i.1 : ℝ) * hDir n)) / (2 * hDir n)) := by
  intro uVec; have hL := L_dir_mulVec_sub_boundary hn u i
  rw [Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    D_dir_mulVec_apply hn u i, sub_eq_iff_eq_add.mp hL,
    dirichletBoundaryVec_apply, dirAdvectionBVec_apply]
  have hh0 : (hDir n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hDir_ne_zero n)
  have h2 : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  split_ifs <;> first | omega | (push_cast; field_simp; ring)

private lemma A_dir_add_smul_D_dir_lcu {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    A_dir n + ((α * (2 * hDir n) : ℝ) : ℂ) • D_dir n =
      (-2 : ℂ) • pauliI n + ((1 - α : ℝ) : ℂ) • incMat n +
        ((1 + α : ℝ) : ℂ) • decMat n + (-1 / 2 : ℂ) • pauliX n +
        (-1 / 2 : ℂ) • cMinusMat n + ((α / 2 : ℝ) : ℂ) • (lastZ n * pauliX n) +
        ((α / 2 : ℝ) : ℂ) • (lastZ n * cMinusMat n) := by
  rw [A_dir_eq_A_per_sub hn, A_per_lcu, D_dir_eq hn, cMat_eq_half_cMinus_add_pauliX, smul_smul]
  have hh : hDir n ≠ 0 := hDir_ne_zero n
  rw [← Complex.ofReal_mul, show α * (2 * hDir n) * (1 / (2 * hDir n)) = α by field_simp]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_add, Matrix.mul_smul]; push_cast; ring

/-- Exact 7-term LCU decomposition for $A_{n,1} + p h_1^2 D_n$ (Eq. `intm_1`). -/
theorem A_dir_add_sq_D_dir_lcu {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    A_dir n + ((p * hDir n ^ 2 : ℝ) : ℂ) • D_dir n =
      (-2 : ℂ) • pauliI n + (((2 - p * hDir n) / 2 : ℝ) : ℂ) • incMat n +
      (((2 + p * hDir n) / 2 : ℝ) : ℂ) • decMat n + (-1 / 2 : ℂ) • pauliX n +
      (-1 / 2 : ℂ) • cMinusMat n + ((hDir n * p / 4 : ℝ) : ℂ) • (lastZ n * pauliX n) +
      ((hDir n * p / 4 : ℝ) : ℂ) • (lastZ n * cMinusMat n) := by
  have h := A_dir_add_smul_D_dir_lcu hn (p * hDir n / 2)
  rw [show p * hDir n / 2 * (2 * hDir n) = p * hDir n ^ 2 by ring] at h; rw [h]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring

private lemma advection_7terms_impl {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    ∃ (coeffs : Fin 7 → ℝ) (unitaries : Fin 7 → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (circuits : Fin 7 → List (QuantumInformation.ElementaryGate (n + 1))),
      A_dir n + ((α * (2 * hDir n) : ℝ) : ℂ) • D_dir n =
        ∑ l : Fin 7, (coeffs l : ℂ) • unitaries l ∧
      (∀ l, unitaries l ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) ∧
      (∀ l, GateBounded (circuits l) (unitaries l)
        2 1 (300 * n + 4) (302 * n) (308 * n + 24) (308 * n + 31)) := by
  have hZ' : GateBounded (QuantumInformation.embedElemCircuit (castSuccEmb' n)
      (({⟨n - 1, by omega⟩} : Finset (Fin n)).toList.map .z)) (lastZ n) 0 1 0 0 0 n := by
    simpa [lastZ_eq_pauliZSite hn] using pauliZSubsetGates_impl n {⟨n - 1, by omega⟩}
  obtain ⟨sgn, Uc, gsC, _, hUsgn, hUcU, hUcG⟩ := cMinus_circuit_impl hn
  let gsX := QuantumInformation.embedElemCircuit (castSuccEmb' n) ((List.finRange n).map .x)
  let gsZ := QuantumInformation.embedElemCircuit (castSuccEmb' n)
    (({⟨n - 1, by omega⟩} : Finset (Fin n)).toList.map .z)
  let coeffs : Fin 7 → ℝ := ![ -2, 1 - α, 1 + α, -1 / 2, -(1 / 2) * sgn, α / 2, (α / 2) * sgn ]
  let unitaries : Fin 7 → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
    ![ pauliI n, incMat n, decMat n, pauliX n, Uc, lastZ n * pauliX n, lastZ n * Uc ]
  let circuits : Fin 7 → List (QuantumInformation.ElementaryGate (n + 1)) :=
    ![ [], QuantumInformation.incrementCircuit n, QuantumInformation.decrementCircuit n, gsX, gsC,
       gsX ++ gsZ, gsC ++ gsZ ]
  refine ⟨coeffs, unitaries, circuits, ?_, ?_, ?_⟩
  · rw [A_dir_add_smul_D_dir_lcu hn, Fin.sum_univ_seven]
    simp only [coeffs, unitaries, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← hUsgn, Matrix.mul_smul, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  · intro l; fin_cases l
    · exact pauliI_mem_unitaryGroup n
    · exact incMat_mem_unitaryGroup n
    · exact decMat_mem_unitaryGroup n
    · exact pauliX_mem_unitaryGroup n
    · exact hUcU
    · exact mul_mem (lastZ_mem_unitaryGroup n) (pauliX_mem_unitaryGroup n)
    · exact mul_mem (lastZ_mem_unitaryGroup n) hUcU
  · intro l; fin_cases l
    · exact (GateBounded.nil n).mono (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
    · exact (GateBounded.inc n).mono (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
    · exact (GateBounded.dec n).mono (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
    · exact (pauliX_impl n).mono (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact hUcG.mono (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact ((pauliX_impl n).append hZ').mono
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact (hUcG.append hZ').mono
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Theorem 8.1 (`thm4`, normalized form $A_{n,1} + p h_1^2 D_n$): 7-term real LCU decomposition
with 1-ancilla circuits using at most $2$ Hadamard gates, $1$ $Z$ gate, and $O(n)$ $X$, CNOT, and
Toffoli gates of linear depth. -/
theorem theorem_4_const_advection {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∃ (coeffs : Fin 7 → ℝ) (unitaries : Fin 7 → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (circuits : Fin 7 → List (QuantumInformation.ElementaryGate (n + 1))),
      A_dir n + ((p * hDir n ^ 2 : ℝ) : ℂ) • D_dir n =
        ∑ l : Fin 7, (coeffs l : ℂ) • unitaries l ∧
      (∀ l, unitaries l ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) ∧
      (∀ l, ImplementsWithAncilla (circuits l) (unitaries l)) ∧
      (∀ l, QuantumInformation.elemCountH (circuits l) ≤ 2) ∧
      (∀ l, QuantumInformation.elemCountZ (circuits l) ≤ 1) ∧
      (∀ l, QuantumInformation.elemCountX (circuits l) ≤ 300 * n + 4) ∧
      (∀ l, QuantumInformation.elemCountCX (circuits l) ≤ 302 * n) ∧
      (∀ l, QuantumInformation.elemCountToffoli (circuits l) ≤ 308 * n + 24) ∧
      (∀ l, QuantumInformation.elemCircuitDepth (circuits l) ≤ 308 * n + 31) := by
  obtain ⟨cs, us, gs, h1, h2, h3⟩ := advection_7terms_impl hn (p * hDir n / 2)
  rw [show p * hDir n / 2 * (2 * hDir n) = p * hDir n ^ 2 by ring] at h1
  exact ⟨cs, us, gs, h1, h2, fun l ↦ (h3 l).1, fun l ↦ (h3 l).2.1, fun l ↦ (h3 l).2.2.1,
    fun l ↦ (h3 l).2.2.2.1, fun l ↦ (h3 l).2.2.2.2.1, fun l ↦ (h3 l).2.2.2.2.2.1,
    fun l ↦ (h3 l).2.2.2.2.2.2⟩

/-- Theorem 8.1 (`thm4`, prose display $A_{n,1} + p h_1 D_n$): rescaling $p \mapsto p / h_1$ yields
the same 7-term real LCU and circuit complexity bounds. -/
theorem theorem_4_prose_variant {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∃ (coeffs : Fin 7 → ℝ) (unitaries : Fin 7 → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (circuits : Fin 7 → List (QuantumInformation.ElementaryGate (n + 1))),
      A_dir n + ((p * hDir n : ℝ) : ℂ) • D_dir n =
        ∑ l : Fin 7, (coeffs l : ℂ) • unitaries l ∧
      (∀ l, unitaries l ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) ∧
      (∀ l, ImplementsWithAncilla (circuits l) (unitaries l)) ∧
      (∀ l, QuantumInformation.elemCountH (circuits l) ≤ 2) ∧
      (∀ l, QuantumInformation.elemCountZ (circuits l) ≤ 1) ∧
      (∀ l, QuantumInformation.elemCountX (circuits l) ≤ 300 * n + 4) ∧
      (∀ l, QuantumInformation.elemCountCX (circuits l) ≤ 302 * n) ∧
      (∀ l, QuantumInformation.elemCountToffoli (circuits l) ≤ 308 * n + 24) ∧
      (∀ l, QuantumInformation.elemCircuitDepth (circuits l) ≤ 308 * n + 31) := by
  obtain ⟨cs, us, gs, h1, h2, h3⟩ := advection_7terms_impl hn (p / 2)
  rw [show p / 2 * (2 * hDir n) = p * hDir n by ring] at h1
  exact ⟨cs, us, gs, h1, h2, fun l ↦ (h3 l).1, fun l ↦ (h3 l).2.1, fun l ↦ (h3 l).2.2.1,
    fun l ↦ (h3 l).2.2.2.1, fun l ↦ (h3 l).2.2.2.2.1, fun l ↦ (h3 l).2.2.2.2.2.1,
    fun l ↦ (h3 l).2.2.2.2.2.2⟩

/-! ### 2. Polynomial-Coefficient Advection-Diffusion (Section 8.2, `thm5`) -/

/-- Boundary forcing vector $\tilde{B}_1$ for polynomial-coefficient advection-diffusion
(Eq. `FD_poiss_var`). -/
noncomputable def polyAdvectionBVec (n : ℕ) (a b : ℝ) (p : Polynomial ℝ) : Fin (2 ^ n) → ℂ :=
  fun i ↦
    (if i.1 = 0 then ((a * (p.eval (hDir n) * hDir n - 2) / (2 * hDir n ^ 2) : ℝ) : ℂ) else 0) +
      (if i.1 + 1 = 2 ^ n then
        ((-b * (p.eval ((2 : ℝ) ^ n * hDir n) * hDir n + 2) / (2 * hDir n ^ 2) : ℝ) : ℂ)
      else 0)

theorem polyAdvectionBVec_def (n : ℕ) (a b : ℝ) (p : Polynomial ℝ) :
    polyAdvectionBVec n a b p = fun i ↦
      (if i.1 = 0 then ((a * (p.eval (hDir n) * hDir n - 2) / (2 * hDir n ^ 2) : ℝ) : ℂ) else 0) +
        (if i.1 + 1 = 2 ^ n then
          ((-b * (p.eval ((2 : ℝ) ^ n * hDir n) * hDir n + 2) / (2 * hDir n ^ 2) : ℝ) : ℂ)
        else 0) := by rfl

@[simp, grind =] theorem polyAdvectionBVec_apply (n : ℕ) (a b : ℝ) (p : Polynomial ℝ)
    (i : Fin (2 ^ n)) :
    polyAdvectionBVec n a b p i =
      (if i.1 = 0 then ((a * (p.eval (hDir n) * hDir n - 2) / (2 * hDir n ^ 2) : ℝ) : ℂ) else 0) +
        (if i.1 + 1 = 2 ^ n then
          ((-b * (p.eval ((2 : ℝ) ^ n * hDir n) * hDir n + 2) / (2 * hDir n ^ 2) : ℝ) : ℂ)
        else 0) := by rfl

/-- Second-order finite-difference stencil for $(L_{n,1} + M(p(x)) D_n)\mathbf{u} - \tilde{B}_1$
(Eq. `FD_poiss_var`). -/
theorem L_dir_add_M_poly_D_dir_mulVec_sub_boundary {n : ℕ} (hn : 1 ≤ n) (u : ℝ → ℝ)
    (p : Polynomial ℝ) (i : Fin (2 ^ n)) :
    let uVec : Fin (2 ^ n) → ℂ := fun j ↦ Complex.ofReal (u (((j.1 + 1 : ℕ) : ℝ) * hDir n))
    ((L_dir n + M_poly n p * D_dir n) *ᵥ uVec) i - polyAdvectionBVec n (u 0) (u 1) p i =
      Complex.ofReal ((u ((i.1 : ℝ) * hDir n) - 2 * u (((i.1 + 1 : ℕ) : ℝ) * hDir n) +
        u (((i.1 + 2 : ℕ) : ℝ) * hDir n)) / hDir n ^ 2 +
        p.eval (((i.1 + 1 : ℕ) : ℝ) * hDir n) *
          (u (((i.1 + 2 : ℕ) : ℝ) * hDir n) - u ((i.1 : ℝ) * hDir n)) / (2 * hDir n)) := by
  intro uVec; have hL := L_dir_mulVec_sub_boundary hn u i
  have hMD : ((M_poly n p * D_dir n) *ᵥ uVec) i =
      Complex.ofReal (p.eval (((i.1 + 1 : ℕ) : ℝ) * hDir n)) * (D_dir n *ᵥ uVec) i := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · rw [M_poly_apply, ite_eq_left rfl]
    · intro j _ hji; rw [M_poly_apply, ite_eq_right hji.symm, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [Matrix.add_mulVec, Pi.add_apply, hMD, D_dir_mulVec_apply hn u i, sub_eq_iff_eq_add.mp hL,
    dirichletBoundaryVec_apply, polyAdvectionBVec_apply]
  have hh0 : (hDir n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hDir_ne_zero n)
  have h2 : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  split_ifs with h1 h2'
  · omega
  · rw [h1]; push_cast; field_simp; ring
  · have hiv : ((i.1 + 1 : ℕ) : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast (by omega : i.1 + 1 = 2 ^ n)
    rw [hiv]; push_cast; field_simp; ring
  · push_cast; field_simp; ring

private lemma dUnit_mem_unitaryGroup {n : ℕ} {Uc : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hUc : Uc ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (l : Fin 4) :
    (![ decMat n, incMat n, lastZ n * pauliX n, lastZ n * Uc ] :
      Fin 4 → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) l ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  fin_cases l
  · exact decMat_mem_unitaryGroup n
  · exact incMat_mem_unitaryGroup n
  · exact mul_mem (lastZ_mem_unitaryGroup n) (pauliX_mem_unitaryGroup n)
  · exact mul_mem (lastZ_mem_unitaryGroup n) hUc

private lemma dCirc_gateBounded {n : ℕ} (hn1 : 1 ≤ n)
    {Uc : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {gsC : List (QuantumInformation.ElementaryGate (n + 1))}
    (hUcG : GateBounded gsC Uc 2 0 (4 + n) (2 * n) (8 * n + 24) (10 * n + 28)) (l : Fin 4) :
    let gsX := QuantumInformation.embedElemCircuit (castSuccEmb' n) ((List.finRange n).map .x)
    let gsZ := QuantumInformation.embedElemCircuit (castSuccEmb' n)
      (({⟨n - 1, by omega⟩} : Finset (Fin n)).toList.map .z)
    GateBounded
      ((![ QuantumInformation.decrementCircuit n, QuantumInformation.incrementCircuit n,
         gsX ++ gsZ, gsC ++ gsZ ] :
        Fin 4 → List (QuantumInformation.ElementaryGate (n + 1))) l)
      ((![ decMat n, incMat n, lastZ n * pauliX n, lastZ n * Uc ] :
        Fin 4 → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) l)
      2 1 (300 * n + 4) (302 * n) (308 * n + 24) (308 * n + 31) := by
  have hZ' : GateBounded (QuantumInformation.embedElemCircuit (castSuccEmb' n)
      (({⟨n - 1, by omega⟩} : Finset (Fin n)).toList.map .z)) (lastZ n) 0 1 0 0 0 n := by
    simpa [lastZ_eq_pauliZSite hn1] using pauliZSubsetGates_impl n {⟨n - 1, by omega⟩}
  fin_cases l
  · exact (GateBounded.dec n).mono (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  · exact (GateBounded.inc n).mono (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  · exact ((pauliX_impl n).append hZ').mono
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact (hUcG.append hZ').mono
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma polyAdvection_tail_sum {n : ℕ} (a : ℝ) (Z : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (dCoeff : Fin 4 → ℝ) (dUnit : Fin 4 → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hD : D_dir n = ∑ l : Fin 4, (dCoeff l : ℂ) • dUnit l) :
    (∑ l : Fin 7, ((if hl : l.1 < 4 then a * dCoeff ⟨l.1, hl⟩ else 0 : ℝ) : ℂ) •
      (if hl : l.1 < 4 then Z * dUnit ⟨l.1, hl⟩ else pauliI n)) =
      (a : ℂ) • (Z * D_dir n) := by
  have hterm : ∀ l : Fin 7,
      ((if hl : l.1 < 4 then a * dCoeff ⟨l.1, hl⟩ else 0 : ℝ) : ℂ) •
        (if hl : l.1 < 4 then Z * dUnit ⟨l.1, hl⟩ else pauliI n) =
      if hl : l.1 < 4 then (a : ℂ) • (Z * ((dCoeff ⟨l.1, hl⟩ : ℂ) • dUnit ⟨l.1, hl⟩)) else 0 := by
    intro l; split_ifs with hl
    · rw [Complex.ofReal_mul, Matrix.mul_smul, smul_smul]
    · simp
  simp_rw [hterm, Fin.sum_univ_seven, hD, Matrix.mul_sum, Finset.smul_sum, Fin.sum_univ_four]
  simp [add_assoc]

/-- Theorem 8.2 (`thm5`, covering both normalized $A_{n,1} + h_1^2 M(p(x)) D_n$ and display
$A_{n,1} + h_1 M(p(x)) D_n$): for $1 \le k < n / 2$ and $\deg p \le k$, admits an explicit real
LCU with $L \le 7 \sum_{j=0}^k \binom{n}{j} \le 7 (ne / k)^k$ terms, each implemented using at most
$2$ Hadamard gates, $k + 1$ $Z$ gates, and $O(n)$ $X$, CNOT, and Toffoli gates of linear depth. -/
theorem theorem_5_poly_advection {n k : ℕ} (hk1 : 1 ≤ k) (hkn : 2 * k < n)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ k) (c : ℝ) :
    ∃ (L : ℕ) (coeffs : Fin L → ℝ) (unitaries : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (circuits : Fin L → List (QuantumInformation.ElementaryGate (n + 1))),
      L ≤ 7 * ∑ j ∈ Finset.range (k + 1), Nat.choose n j ∧
      (L : ℝ) ≤ 7 * (n * Real.exp 1 / k) ^ k ∧
      A_dir n + (c : ℂ) • (M_poly n p * D_dir n) = ∑ l : Fin L, (coeffs l : ℂ) • unitaries l ∧
      (∀ l, unitaries l ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) ∧
      (∀ l, ImplementsWithAncilla (circuits l) (unitaries l)) ∧
      (∀ l, QuantumInformation.elemCountH (circuits l) ≤ 2) ∧
      (∀ l, QuantumInformation.elemCountZ (circuits l) ≤ k + 1) ∧
      (∀ l, QuantumInformation.elemCountX (circuits l) ≤ 300 * n + 4) ∧
      (∀ l, QuantumInformation.elemCountCX (circuits l) ≤ 302 * n) ∧
      (∀ l, QuantumInformation.elemCountToffoli (circuits l) ≤ 308 * n + 24) ∧
      (∀ l, QuantumInformation.elemCircuitDepth (circuits l) ≤ 309 * n + 31) := by
  have hn1 : 1 ≤ n := by omega
  have hkn' : k ≤ n := by omega
  obtain ⟨S, hS_def⟩ :
      ∃ S : Finset (Finset (Fin n)), S = Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card ≤ k) :=
    ⟨_, rfl⟩
  let cα : Finset (Fin n) → ℝ := fun α ↦
    (∑ j ∈ Finset.Icc α.card k, p.coeff j * polyRecCoeff n j α / 2 ^ j) * polySubsetCoeff n α
  have hM : M_poly n p = ∑ α ∈ S, (cα α : ℂ) • pauliZSubset n α := by
    rw [hS_def, M_poly_lcu_of_le n p hp]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    dsimp only [cα]; push_cast; rfl
  obtain ⟨sgn, Uc, gsC, _, hUsgn, hUcU, hUcG⟩ := cMinus_circuit_impl hn1
  let gsX := QuantumInformation.embedElemCircuit (castSuccEmb' n) ((List.finRange n).map .x)
  let gsZ := QuantumInformation.embedElemCircuit (castSuccEmb' n)
    (({⟨n - 1, by omega⟩} : Finset (Fin n)).toList.map .z)
  let dUnit : Fin 4 → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
    ![ decMat n, incMat n, lastZ n * pauliX n, lastZ n * Uc ]
  let dCoeff : Fin 4 → ℝ :=
    ![ 1 / (2 * hDir n), -1 / (2 * hDir n), 1 / (4 * hDir n), sgn / (4 * hDir n) ]
  let dCirc : Fin 4 → List (QuantumInformation.ElementaryGate (n + 1)) :=
    ![ QuantumInformation.decrementCircuit n, QuantumInformation.incrementCircuit n,
       gsX ++ gsZ, gsC ++ gsZ ]
  have hD_eq : D_dir n = ∑ l : Fin 4, (dCoeff l : ℂ) • dUnit l := by
    rw [D_dir_eq hn1, cMat_eq_half_cMinus_add_pauliX, ← hUsgn, Fin.sum_univ_four]
    ext i j; simp only [dCoeff, dUnit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_add,
      Matrix.mul_smul]; push_cast; ring
  obtain ⟨c0, u0, gs0, h0_eq, h0_U, h0_G⟩ := advection_7terms_impl hn1 (c * cα ∅ / (2 * hDir n))
  obtain ⟨eIdx⟩ : Nonempty ({s : Finset (Fin n) // s ∈ S} × Fin 7 ≃ Fin (S.card * 7)) :=
    ⟨(Equiv.prodCongr (Fintype.equivFinOfCardEq (Fintype.card_coe S))
      (Equiv.refl (Fin 7))).trans finProdFinEquiv⟩
  obtain ⟨L, hL_def⟩ : ∃ L : ℕ, L = S.card * 7 := ⟨_, rfl⟩
  subst hL_def
  have hL_card : S.card * 7 = 7 * ∑ j ∈ Finset.range (k + 1), Nat.choose n j := by
    rw [hS_def, mul_comm, card_filter_card_le]
  let coeffs : Fin (S.card * 7) → ℝ := fun idx ↦ let q := eIdx.symm idx
    if q.1.1 = ∅ then c0 q.2
    else if hl : q.2.1 < 4 then c * cα q.1.1 * dCoeff ⟨q.2.1, hl⟩ else 0
  let unitaries : Fin (S.card * 7) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := fun idx ↦
    let q := eIdx.symm idx
    if q.1.1 = ∅ then u0 q.2
    else if hl : q.2.1 < 4 then pauliZSubset n q.1.1 * dUnit ⟨q.2.1, hl⟩ else pauliI n
  let circuits : Fin (S.card * 7) → List (QuantumInformation.ElementaryGate (n + 1)) := fun idx ↦
    let q := eIdx.symm idx
    if q.1.1 = ∅ then gs0 q.2
    else if hl : q.2.1 < 4 then dCirc ⟨q.2.1, hl⟩ ++
      QuantumInformation.embedElemCircuit (castSuccEmb' n) (q.1.1.toList.map .z) else []
  have hGate : ∀ idx, GateBounded (circuits idx) (unitaries idx)
      2 (k + 1) (300 * n + 4) (302 * n) (308 * n + 24) (309 * n + 31) := fun idx ↦ by
    dsimp only [circuits, unitaries]; split_ifs with h0 hl
    · exact (h0_G _).mono (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have hcard : (eIdx.symm idx).1.1.card ≤ k := by
        have hmem := Eq.mp (congrArg ((eIdx.symm idx).1.1 ∈ ·) hS_def) (eIdx.symm idx).1.2
        exact (Finset.mem_filter.mp hmem).2
      have hdG := dCirc_gateBounded hn1 hUcG ⟨(eIdx.symm idx).2.1, hl⟩
      exact (hdG.append (pauliZSubsetGates_impl n _)).mono
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact (GateBounded.nil n).mono (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
  refine ⟨S.card * 7, coeffs, unitaries, circuits, hL_card.le, ?_, ?_, ?_,
    fun l ↦ (hGate l).1, fun l ↦ (hGate l).2.1, fun l ↦ (hGate l).2.2.1,
    fun l ↦ (hGate l).2.2.2.1, fun l ↦ (hGate l).2.2.2.2.1,
    fun l ↦ (hGate l).2.2.2.2.2.1, fun l ↦ (hGate l).2.2.2.2.2.2⟩
  · rw [hL_card]; push_cast
    exact mul_le_mul_of_nonneg_left (sum_choose_le_exp_bound hk1 hkn') (by norm_num)
  · rw [Fintype.sum_equiv eIdx.symm _ (fun q : {s : Finset (Fin n) // s ∈ S} × Fin 7 ↦
        ((if q.1.1 = ∅ then c0 q.2
          else if hl : q.2.1 < 4 then c * cα q.1.1 * dCoeff ⟨q.2.1, hl⟩ else 0 : ℝ) : ℂ) •
          (if q.1.1 = ∅ then u0 q.2
          else if hl : q.2.1 < 4 then pauliZSubset n q.1.1 * dUnit ⟨q.2.1, hl⟩ else pauliI n))
        (fun idx ↦ rfl), Fintype.sum_prod_type]
    have h0mem : (∅ : Finset (Fin n)) ∈ S := by
      rw [hS_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    have hsplit : (∑ s : {s : Finset (Fin n) // s ∈ S}, ∑ l : Fin 7,
          ((if s.1 = ∅ then c0 l
            else if hl : l.1 < 4 then c * cα s.1 * dCoeff ⟨l.1, hl⟩ else 0 : ℝ) : ℂ) •
            (if s.1 = ∅ then u0 l
            else if hl : l.1 < 4 then pauliZSubset n s.1 * dUnit ⟨l.1, hl⟩ else pauliI n)) =
        (∑ α ∈ S, ∑ l : Fin 7, ((if α = ∅ then c0 l
          else if hl : l.1 < 4 then c * cα α * dCoeff ⟨l.1, hl⟩ else 0 : ℝ) : ℂ) •
          (if α = ∅ then u0 l
          else if hl : l.1 < 4 then pauliZSubset n α * dUnit ⟨l.1, hl⟩ else pauliI n)) :=
      Finset.sum_coe_sort S (fun α ↦ ∑ l : Fin 7, ((if α = ∅ then c0 l
        else if hl : l.1 < 4 then c * cα α * dCoeff ⟨l.1, hl⟩ else 0 : ℝ) : ℂ) •
        (if α = ∅ then u0 l
        else if hl : l.1 < 4 then pauliZSubset n α * dUnit ⟨l.1, hl⟩ else pauliI n))
    rw [hsplit, ← Finset.add_sum_erase S _ h0mem]
    have hhead : (∑ l : Fin 7, ((if (∅ : Finset (Fin n)) = ∅ then c0 l
          else if hl : l.1 < 4 then c * cα ∅ * dCoeff ⟨l.1, hl⟩ else 0 : ℝ) : ℂ) •
          (if (∅ : Finset (Fin n)) = ∅ then u0 l
          else if hl : l.1 < 4 then pauliZSubset n ∅ * dUnit ⟨l.1, hl⟩ else pauliI n)) =
        A_dir n + ((c : ℂ) * (cα ∅ : ℂ)) • (pauliZSubset n ∅ * D_dir n) := by
      simp only [↓reduceIte]; rw [← h0_eq, pauliZSubset_empty, one_mul]
      have hh0 : hDir n ≠ 0 := hDir_ne_zero n
      rw [show (c * cα ∅ / (2 * hDir n) * (2 * hDir n)) = c * cα ∅ by field_simp,
        Complex.ofReal_mul]
    have htail : (∑ α ∈ S.erase ∅, ∑ l : Fin 7, ((if α = ∅ then c0 l
          else if hl : l.1 < 4 then c * cα α * dCoeff ⟨l.1, hl⟩ else 0 : ℝ) : ℂ) •
          (if α = ∅ then u0 l
          else if hl : l.1 < 4 then pauliZSubset n α * dUnit ⟨l.1, hl⟩ else pauliI n)) =
        ∑ α ∈ S.erase ∅, ((c : ℂ) * (cα α : ℂ)) • (pauliZSubset n α * D_dir n) := by
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hne : α ≠ ∅ := (Finset.mem_erase.mp hα).1
      simp only [ite_eq_right hne, ← Complex.ofReal_mul]
      exact polyAdvection_tail_sum (c * cα α) (pauliZSubset n α) dCoeff dUnit hD_eq
    rw [hhead, htail, add_assoc]
    congr 1
    rw [hM, Finset.sum_mul, Finset.smul_sum,
      ← Finset.add_sum_erase S (fun α ↦ (c : ℂ) • (((cα α : ℂ) • pauliZSubset n α) * D_dir n))
        h0mem]
    congr 1
    · rw [smul_mul_assoc, mul_smul]
    · exact Finset.sum_congr rfl fun α _ ↦ by rw [smul_mul_assoc, mul_smul]
  · intro idx; dsimp only [unitaries]; split_ifs with h0 hl
    · exact h0_U _
    · exact mul_mem (pauliZSubset_mem_unitaryGroup n _)
        (dUnit_mem_unitaryGroup hUcU ⟨(eIdx.symm idx).2.1, hl⟩)
    · exact pauliI_mem_unitaryGroup n

/-- Normalized Section 8.2 form of `thm5` ($A_{n,1} + h_1^2 M(p(x)) D_n$). -/
theorem theorem_5_poly_advection_sq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : 2 * k < n)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ k) :
    ∃ (L : ℕ) (coeffs : Fin L → ℝ) (unitaries : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (circuits : Fin L → List (QuantumInformation.ElementaryGate (n + 1))),
      L ≤ 7 * ∑ j ∈ Finset.range (k + 1), Nat.choose n j ∧
      (L : ℝ) ≤ 7 * (n * Real.exp 1 / k) ^ k ∧
      A_dir n + ((hDir n ^ 2 : ℝ) : ℂ) • (M_poly n p * D_dir n) =
        ∑ l : Fin L, (coeffs l : ℂ) • unitaries l ∧
      (∀ l, unitaries l ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) ∧
      (∀ l, ImplementsWithAncilla (circuits l) (unitaries l)) ∧
      (∀ l, QuantumInformation.elemCountH (circuits l) ≤ 2) ∧
      (∀ l, QuantumInformation.elemCountZ (circuits l) ≤ k + 1) ∧
      (∀ l, QuantumInformation.elemCountX (circuits l) ≤ 300 * n + 4) ∧
      (∀ l, QuantumInformation.elemCountCX (circuits l) ≤ 302 * n) ∧
      (∀ l, QuantumInformation.elemCountToffoli (circuits l) ≤ 308 * n + 24) ∧
      (∀ l, QuantumInformation.elemCircuitDepth (circuits l) ≤ 309 * n + 31) :=
  theorem_5_poly_advection hk1 hkn p hp (hDir n ^ 2)

/-- Equation `thm5_eq` display form ($A_{n,1} + h_1 M(p(x)) D_n$). -/
theorem theorem_5_poly_advection_prose {n k : ℕ} (hk1 : 1 ≤ k) (hkn : 2 * k < n)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ k) :
    ∃ (L : ℕ) (coeffs : Fin L → ℝ) (unitaries : Fin L → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (circuits : Fin L → List (QuantumInformation.ElementaryGate (n + 1))),
      L ≤ 7 * ∑ j ∈ Finset.range (k + 1), Nat.choose n j ∧
      (L : ℝ) ≤ 7 * (n * Real.exp 1 / k) ^ k ∧
      A_dir n + ((hDir n : ℝ) : ℂ) • (M_poly n p * D_dir n) =
        ∑ l : Fin L, (coeffs l : ℂ) • unitaries l ∧
      (∀ l, unitaries l ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) ∧
      (∀ l, ImplementsWithAncilla (circuits l) (unitaries l)) ∧
      (∀ l, QuantumInformation.elemCountH (circuits l) ≤ 2) ∧
      (∀ l, QuantumInformation.elemCountZ (circuits l) ≤ k + 1) ∧
      (∀ l, QuantumInformation.elemCountX (circuits l) ≤ 300 * n + 4) ∧
      (∀ l, QuantumInformation.elemCountCX (circuits l) ≤ 302 * n) ∧
      (∀ l, QuantumInformation.elemCountToffoli (circuits l) ≤ 308 * n + 24) ∧
      (∀ l, QuantumInformation.elemCircuitDepth (circuits l) ≤ 309 * n + 31) :=
  theorem_5_poly_advection hk1 hkn p hp (hDir n)

/-- Non-degenerate instantiation of `theorem_5_poly_advection` on $n = 3$ qubits with linear
advection polynomial $p(x) = x + 1$ ($\deg p = 1$). -/
theorem theorem_5_poly_advection_nonvacuous :
    ∃ (L : ℕ) (coeffs : Fin L → ℝ) (unitaries : Fin L → Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ)
      (circuits : Fin L → List (QuantumInformation.ElementaryGate 4)),
      L ≤ 28 ∧
      A_dir 3 + ((hDir 3 ^ 2 : ℝ) : ℂ) • (M_poly 3 (Polynomial.X + 1) * D_dir 3) =
        ∑ l : Fin L, (coeffs l : ℂ) • unitaries l ∧
      (∀ l, unitaries l ∈ Matrix.unitaryGroup (Fin (2 ^ 3)) ℂ) ∧
      (∀ l, ImplementsWithAncilla (circuits l) (unitaries l)) := by
  have hdeg : (Polynomial.X + (1 : Polynomial ℝ)).natDegree ≤ 1 := by compute_degree!
  obtain ⟨L, coeffs, unitaries, circuits, hL, _, hEq, hU, hImpl, _⟩ :=
    theorem_5_poly_advection (n := 3) (k := 1) le_rfl (by decide)
      (Polynomial.X + 1) hdeg (hDir 3 ^ 2)
  have hsum : 7 * ∑ j ∈ Finset.range 2, Nat.choose 3 j = 28 := by decide
  exact ⟨L, coeffs, unitaries, circuits, hL.trans hsum.le, hEq, hU, hImpl⟩

end Papers.arxiv_2601_06370
