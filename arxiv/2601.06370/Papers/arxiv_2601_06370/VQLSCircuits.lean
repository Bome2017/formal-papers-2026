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

public import Papers.arxiv_2601_06370.Decompositions
public import Papers.arxiv_2601_06370.Complexity

/-!
# Controlled LCU Circuits and $|-\rangle$-Ancilla Semantics for VQLS

Controlled-unitary circuit constructions on `(n + 2)` qubits (control qubit `0`, $n$-qubit system
register `1..n`, and work ancilla `n + 1`) for the VQLS Hadamard tests in Section 6.2 of Hogancamp,
Demirdjian, and Gunlycke (`arXiv:2601.06370v1`), proved under standard Lean axioms:
- Register embeddings `sysEmbed` and `sysAncEmbed`, bitstring packer `vqlsBits`, $|-\rangle$-ancilla
  state `ketMinusAnc`, and the compositional controlled-action predicate `ActsCtrlOnMinusAnc`.
- Controlled increment/decrement circuits `ctrlIncCircuit` and `ctrlDecCircuit` with exact ket and
  $|-\rangle$-ancilla semantics (`ctrlIncDecCircuit_ket`, `ctrlIncCircuit_acts`,
  `ctrlDecCircuit_acts`).
- Multi-controlled-$Z$ and phase-kickback circuits (`ctrlZSiteMczCircuit`, `ctrlCkzMczCircuit`,
  `phaseKickbackCircuit`, `ctrlZSiteKickbackCircuit`, `ctrlCkzKickbackCircuit`) and Toffoli
  phase-kickback semantics (`ctrlZSiteToffoli_acts`).
- $Z$-free, $H$-free controlled LCU circuit family `vqlsLcuCtrlBody` realizing every 1D unitary
  `oneDimLcuUnitary n α l` (`vqlsLcuCtrlBody_counts`, `vqlsLcuCtrlBody_acts`) and reality of
  elementary circuit matrices (`elemCircuitUnitary_matrix_real`).
-/

public section

namespace Papers.arxiv_2601_06370

open scoped BigOperators Matrix MatrixGroups InnerProductSpace

/-! ### 1. Register Embeddings, 1D LCU Unitary Family, and $|-\rangle$-Ancilla Semantics -/

/-- Embedding of the $n$-qubit system register into qubits `1..n` of `(n + 2)` qubits. -/
def sysEmbed (n : ℕ) : Fin n ↪ Fin (n + 2) :=
  ⟨fun i ↦ ⟨i.1 + 1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

@[simp] theorem sysEmbed_apply (n : ℕ) (i : Fin n) : (sysEmbed n i).1 = i.1 + 1 := by rfl

private lemma sysEmbed_ne_zero (n : ℕ) (i : Fin n) : (0 : Fin (n + 2)) ≠ sysEmbed n i :=
  Fin.ne_of_val_ne (by change (0 : ℕ) ≠ i.1 + 1; omega)

private lemma sysEmbed_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) : sysEmbed n i ≠ sysEmbed n j :=
  (sysEmbed n).injective.ne h

private lemma sysEmbed_ne_last (n : ℕ) (i : Fin n) : sysEmbed n i ≠ Fin.last (n + 1) :=
  Fin.ne_of_val_ne (by change (i.1 + 1 : ℕ) ≠ n + 1; have := i.isLt; omega)

/-- Embedding of the `(n + 1)`-qubit increment register + dirty ancilla into qubits `1..n+1` of
`(n + 2)` qubits. -/
def sysAncEmbed (n : ℕ) : Fin (n + 1) ↪ Fin (n + 2) :=
  ⟨Fin.succ, Fin.succ_injective (n + 1)⟩

@[simp] theorem sysAncEmbed_apply (n : ℕ) (i : Fin (n + 1)) : sysAncEmbed n i = i.succ := by rfl

/-- 1D LCU unitary indexed by boundary-condition type (`0` Dirichlet, `1` Periodic,
`2` Neumann/Robin) and term index. -/
def oneDimLcuUnitary (n : ℕ) :
    (α : Fin 3) → Fin (highDimNumTerms α) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0, l => dirUnitary n ⟨l.1, by simpa using l.isLt⟩
  | 1, l => perUnitary n ⟨l.1, by simpa using l.isLt⟩
  | 2, l => nrUnitary n ⟨l.1, by simpa using l.isLt⟩

theorem oneDimLcuUnitary_def (n : ℕ) (α : Fin 3) (l : Fin (highDimNumTerms α)) :
    oneDimLcuUnitary n α l = match α, l with
      | 0, l => dirUnitary n ⟨l.1, by simpa using l.isLt⟩
      | 1, l => perUnitary n ⟨l.1, by simpa using l.isLt⟩
      | 2, l => nrUnitary n ⟨l.1, by simpa using l.isLt⟩ := by rfl

theorem oneDimLcuUnitary_mem_unitaryGroup (n : ℕ) (α : Fin 3) (l : Fin (highDimNumTerms α)) :
    oneDimLcuUnitary n α l ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  match α, l with
  | 0, l => exact dirUnitary_mem_unitaryGroup n _
  | 1, l => exact perUnitary_mem_unitaryGroup n _
  | 2, l => exact nrUnitary_mem_unitaryGroup n _

private lemma matrix_mul_im_zero {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ a b, (A a b).im = 0) (hB : ∀ a b, (B a b).im = 0) (a b : Fin N) :
    ((A * B) a b).im = 0 := by
  rw [Matrix.mul_apply, Complex.im_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [Complex.mul_im, hA a k, hB k b]

theorem oneDimLcuUnitary_real (n : ℕ) (α : Fin 3) (l : Fin (highDimNumTerms α))
    (a b : Fin (2 ^ n)) : (oneDimLcuUnitary n α l a b).im = 0 := by
  have hI : ∀ x y, (pauliI n x y).im = 0 := fun x y ↦ by rw [pauliI_apply]; split_ifs <;> simp
  have hInc : ∀ x y, (incMat n x y).im = 0 := fun x y ↦ by rw [incMat_apply]; split_ifs <;> simp
  have hDec : ∀ x y, (decMat n x y).im = 0 := fun x y ↦ by rw [decMat_apply]; split_ifs <;> simp
  have hX : ∀ x y, (pauliX n x y).im = 0 := fun x y ↦ by rw [pauliX_apply]; split_ifs <;> simp
  have hFX : ∀ x y, (firstX n x y).im = 0 := fun x y ↦ by rw [firstX_apply]; split_ifs <;> simp
  have hLX : ∀ x y, (lastX n x y).im = 0 := fun x y ↦ by rw [lastX_apply]; split_ifs <;> simp
  have hLZ : ∀ x y, (lastZ n x y).im = 0 := fun x y ↦ by rw [lastZ_apply]; split_ifs <;> simp
  have hB : ∀ x y, (bMat n x y).im = 0 := fun x y ↦ by rw [bMat_apply]; split_ifs <;> simp
  have hCM : ∀ x y, (cMinusMat n x y).im = 0 := fun x y ↦ by
    rw [cMinusMat_apply]; split_ifs <;> simp
  have hCkz : ∀ x y, (idKronCkz n x y).im = 0 := fun x y ↦ by
    by_cases hn : 1 ≤ n
    · rw [idKronCkz_apply hn]; split_ifs <;> simp
    · rw [idKronCkz_def, dite_eq_right hn, Matrix.one_apply]; split_ifs <;> simp
  match α, l with
  | 0, l =>
    dsimp only [oneDimLcuUnitary]; rw [dirUnitary_def]
    match (⟨l.1, by simpa using l.isLt⟩ : Fin 5) with
    | 0 => exact hI a b
    | 1 => exact hInc a b
    | 2 => exact hDec a b
    | 3 => exact hX a b
    | 4 =>
      exact matrix_mul_im_zero (matrix_mul_im_zero (matrix_mul_im_zero
        (matrix_mul_im_zero (matrix_mul_im_zero hFX hB) hFX) hCkz) hB) hFX a b
  | 1, l =>
    dsimp only [oneDimLcuUnitary]; rw [perUnitary_def]
    match (⟨l.1, by simpa using l.isLt⟩ : Fin 3) with
    | 0 => exact hI a b
    | 1 => exact hInc a b
    | 2 => exact hDec a b
  | 2, l =>
    dsimp only [oneDimLcuUnitary]; rw [nrUnitary_def]
    match (⟨l.1, by simpa using l.isLt⟩ : Fin 10) with
    | 0 => exact hI a b
    | 1 => exact hLX a b
    | 2 => exact hX a b
    | 3 => exact hLZ a b
    | 4 => exact hInc a b
    | 5 => exact hDec a b
    | 6 => exact hCM a b
    | 7 => exact matrix_mul_im_zero hX hCM a b
    | 8 => exact matrix_mul_im_zero (matrix_mul_im_zero hX hCM) hLZ a b
    | 9 => exact matrix_mul_im_zero (matrix_mul_im_zero hX hCM) hLX a b

/-- Bitstring on `(n + 2)` qubits packing control bit `a` at qubit `0`, $n$-qubit system bits `x`
at qubits `1..n`, and work ancilla bit `g` at qubit `n + 1`. -/
def vqlsBits {n : ℕ} (a : Bool) (x : Fin n → Bool) (g : Bool) : Fin (n + 2) → Bool :=
  fun q ↦ if h0 : q.1 = 0 then a else if hn : q.1 ≤ n then x ⟨q.1 - 1, by omega⟩ else g

theorem vqlsBits_def {n : ℕ} (a : Bool) (x : Fin n → Bool) (g : Bool) :
    vqlsBits a x g = fun q ↦
      if h0 : q.1 = 0 then a else if hn : q.1 ≤ n then x ⟨q.1 - 1, by omega⟩ else g := by rfl

@[simp] theorem vqlsBits_zero {n : ℕ} (a : Bool) (x : Fin n → Bool) (g : Bool) :
    vqlsBits a x g 0 = a := by rw [vqlsBits_def]; simp

@[simp] theorem vqlsBits_sysEmbed {n : ℕ} (a : Bool) (x : Fin n → Bool) (g : Bool) (i : Fin n) :
    vqlsBits a x g (sysEmbed n i) = x i := by
  rw [vqlsBits_def]; simp [Nat.succ_le_of_lt i.isLt]

@[simp] theorem vqlsBits_last {n : ℕ} (a : Bool) (x : Fin n → Bool) (g : Bool) :
    vqlsBits a x g (Fin.last (n + 1)) = g := by rw [vqlsBits_def]; simp

@[simp] theorem vqlsBits_comp_sysAncEmbed {n : ℕ} (a : Bool) (x : Fin n → Bool) (g : Bool) :
    vqlsBits a x g ∘ sysAncEmbed n = ancillaExtendBool x g := by
  ext q
  simp only [Function.comp_apply, sysAncEmbed_apply, vqlsBits_def, ancillaExtendBool_def,
    Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
  by_cases hq : q.1 < n
  · simp [hq, show q.1 + 1 ≤ n from hq]
  · simp [hq, show ¬(q.1 + 1 ≤ n) by omega]

@[simp] theorem vqlsBits_eq_iff {n : ℕ} (a₁ a₂ : Bool) (x₁ x₂ : Fin n → Bool) (g₁ g₂ : Bool) :
    vqlsBits a₁ x₁ g₁ = vqlsBits a₂ x₂ g₂ ↔ a₁ = a₂ ∧ x₁ = x₂ ∧ g₁ = g₂ :=
  ⟨fun h ↦ ⟨by simpa using congrFun h 0,
    funext fun i ↦ by simpa using congrFun h (sysEmbed n i),
    by simpa using congrFun h (Fin.last (n + 1))⟩,
   fun ⟨ha, hx, hg⟩ ↦ ha ▸ hx ▸ hg ▸ rfl⟩

private lemma bitFlip_last_vqlsBits {n : ℕ} (a : Bool) (x : Fin n → Bool) (g : Bool) :
    QuantumInformation.bitFlip (Fin.last (n + 1)) (vqlsBits a x g) = vqlsBits a x (!g) := by
  ext q
  by_cases hq : q = Fin.last (n + 1)
  · subst hq; simp [QuantumInformation.bitFlip_same]
  · rw [QuantumInformation.bitFlip_ne _ hq, vqlsBits_def, vqlsBits_def]; dsimp only
    have hlt : q.1 < n + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ q.isLt) (Fin.val_ne_of_ne hq)
    split_ifs <;> first | rfl | omega

private lemma extend_sysEmbed_vqlsBits {n : ℕ} (a : Bool) (x y : Fin n → Bool) (g : Bool) :
    Function.extend (sysEmbed n) y (vqlsBits a x g) = vqlsBits a y g := by
  ext q
  by_cases h0 : q.1 = 0
  · have hq0 : q = 0 := Fin.ext h0; subst hq0
    rw [Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ ↦ (sysEmbed_ne_zero n i) hi.symm)]; simp
  · by_cases hn : q.1 ≤ n
    · have hq : q = sysEmbed n ⟨q.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hq, (sysEmbed n).injective.extend_apply, vqlsBits_sysEmbed]
    · have hql : q = Fin.last (n + 1) := Fin.ext (by simp; omega); subst hql
      rw [Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ ↦ sysEmbed_ne_last n i hi)]; simp

private lemma extend_sysAncEmbed_vqlsBits {n : ℕ} (a : Bool) (x y : Fin n → Bool) (g g' : Bool) :
    Function.extend (sysAncEmbed n) (ancillaExtendBool y g') (vqlsBits a x g) =
      vqlsBits a y g' := by
  ext q
  refine Fin.cases ?_ (fun i ↦ ?_) q
  · rw [Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ ↦ Fin.succ_ne_zero i hi)]; simp
  · change Function.extend (sysAncEmbed n) (ancillaExtendBool y g') (vqlsBits a x g)
        (sysAncEmbed n i) = (vqlsBits a y g' ∘ sysAncEmbed n) i
    rw [(sysAncEmbed n).injective.extend_apply, vqlsBits_comp_sysAncEmbed]

/-- Product state $|a\rangle_0 \otimes |x\rangle_{1..n} \otimes |-\rangle_{n+1}$ on `(n + 2)`
qubits with work ancilla in $|-\rangle = \frac{1}{\sqrt{2}}(|0\rangle - |1\rangle)$. -/
noncomputable def ketMinusAnc {n : ℕ} (a : Bool) (x : Fin n → Bool) :
    QuantumInformation.QubitSpace (n + 2) :=
  ((1 : ℂ) / (Real.sqrt 2 : ℂ)) •
    (QuantumInformation.ket (vqlsBits a x false) - QuantumInformation.ket (vqlsBits a x true))

theorem ketMinusAnc_def {n : ℕ} (a : Bool) (x : Fin n → Bool) :
    ketMinusAnc a x = ((1 : ℂ) / (Real.sqrt 2 : ℂ)) •
      (QuantumInformation.ket (vqlsBits a x false) -
        QuantumInformation.ket (vqlsBits a x true)) := by rfl

/-- Predicate expressing that an `(n + 2)`-qubit unitary `U` acts as controlled-$M$ on the
$|-\rangle$-ancilla subspace: it fixes $|0\rangle|x\rangle|-\rangle$ and maps
$|1\rangle|x\rangle|-\rangle$ to $\sum_y M_{y, x} |1\rangle|y\rangle|-\rangle$. -/
def ActsCtrlOnMinusAnc {n : ℕ}
    (U : QuantumInformation.QubitSpace (n + 2) ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace (n + 2))
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  (∀ x : Fin n → Bool, U (ketMinusAnc false x) = ketMinusAnc false x) ∧
    (∀ x : Fin n → Bool, U (ketMinusAnc true x) =
      ∑ y : Fin n → Bool,
        M (QuantumInformation.qubitIndexEquiv n y) (QuantumInformation.qubitIndexEquiv n x) •
          ketMinusAnc true y)

theorem ActsCtrlOnMinusAnc_def {n : ℕ}
    (U : QuantumInformation.QubitSpace (n + 2) ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace (n + 2))
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ActsCtrlOnMinusAnc U M ↔
      (∀ x : Fin n → Bool, U (ketMinusAnc false x) = ketMinusAnc false x) ∧
        (∀ x : Fin n → Bool, U (ketMinusAnc true x) =
          ∑ y : Fin n → Bool,
            M (QuantumInformation.qubitIndexEquiv n y) (QuantumInformation.qubitIndexEquiv n x) •
              ketMinusAnc true y) := by rfl

theorem ActsCtrlOnMinusAnc.refl (n : ℕ) :
    ActsCtrlOnMinusAnc (LinearIsometryEquiv.refl ℂ (QuantumInformation.QubitSpace (n + 2)))
      (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  refine ⟨fun _ ↦ rfl, fun x ↦ ?_⟩
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    simp [Matrix.one_apply_ne ((QuantumInformation.qubitIndexEquiv n).injective.ne hyx)]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

theorem ActsCtrlOnMinusAnc.trans {n : ℕ}
    {U₁ U₂ : QuantumInformation.QubitSpace (n + 2) ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace (n + 2)}
    {M₁ M₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h₁ : ActsCtrlOnMinusAnc U₁ M₁) (h₂ : ActsCtrlOnMinusAnc U₂ M₂) :
    ActsCtrlOnMinusAnc (U₁.trans U₂) (M₂ * M₁) := by
  refine ⟨fun x ↦ by rw [LinearIsometryEquiv.trans_apply, h₁.1 x, h₂.1 x], fun x ↦ ?_⟩
  rw [LinearIsometryEquiv.trans_apply, h₁.2 x, map_sum]
  simp_rw [map_smul, h₂.2, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_smul, Matrix.mul_apply]
  congr 1
  exact Fintype.sum_equiv (QuantumInformation.qubitIndexEquiv n) _ _ fun _ ↦ mul_comm _ _

theorem ActsCtrlOnMinusAnc.symm {n : ℕ}
    {U : QuantumInformation.QubitSpace (n + 2) ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace (n + 2)}
    {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hU : ActsCtrlOnMinusAnc U M) (hM : M ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    ActsCtrlOnMinusAnc U.symm Mᴴ := by
  refine ⟨fun x ↦ U.injective (by rw [LinearIsometryEquiv.apply_symm_apply, hU.1 x]), fun x ↦ ?_⟩
  apply U.injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_sum]
  simp_rw [map_smul, hU.2, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hMM : M * Mᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hM)
  have hsum : ∀ z : Fin n → Bool,
      (∑ y : Fin n → Bool,
        Mᴴ (QuantumInformation.qubitIndexEquiv n y) (QuantumInformation.qubitIndexEquiv n x) *
          M (QuantumInformation.qubitIndexEquiv n z) (QuantumInformation.qubitIndexEquiv n y)) =
      (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
        (QuantumInformation.qubitIndexEquiv n z) (QuantumInformation.qubitIndexEquiv n x) := by
    intro z; rw [← hMM, Matrix.mul_apply]
    exact Fintype.sum_equiv (QuantumInformation.qubitIndexEquiv n) _ _ fun _ ↦ mul_comm _ _
  simp_rw [← Finset.sum_smul, hsum]
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hzx
    simp [Matrix.one_apply_ne ((QuantumInformation.qubitIndexEquiv n).injective.ne hzx)]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-! ### 2. Controlled Increment/Decrement Circuits and Phase-Kickback Primitives -/

private lemma vqlsBorrowAncilla_exists (n : ℕ) (hn : 3 ≤ n)
    (g : QuantumInformation.ElementaryGate (n + 2)) :
    (Finset.univ \ insert (0 : Fin (n + 2)) (QuantumInformation.elemGateSupport g)).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
  have hc1 := Finset.card_le_card h
  have hc2 : (QuantumInformation.elemGateSupport g).card ≤ 3 := by
    cases g with
    | h t | z t | x t => simp
    | cx c t _ =>
      simp only [QuantumInformation.elemGateSupport_cx]
      exact (Finset.card_insert_le c {t}).trans (by simp)
    | toffoli c₁ c₂ t _ _ =>
      simp only [QuantumInformation.elemGateSupport_toffoli]
      exact (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le c₂ {t}).trans (by simp)))
  have hc3 : (insert (0 : Fin (n + 2)) (QuantumInformation.elemGateSupport g)).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (by omega)
  simp only [Finset.card_univ, Fintype.card_fin] at hc1; omega

private noncomputable def vqlsBorrowAncilla (n : ℕ)
    (g : QuantumInformation.ElementaryGate (n + 2)) : Fin (n + 2) :=
  if h3 : 3 ≤ n then Classical.choose (vqlsBorrowAncilla_exists n h3 g) else Fin.last (n + 1)

private lemma vqlsBorrowAncilla_mem {n : ℕ} (hn : 3 ≤ n)
    (g : QuantumInformation.ElementaryGate (n + 2)) :
    vqlsBorrowAncilla n g ∉ insert (0 : Fin (n + 2)) (QuantumInformation.elemGateSupport g) := by
  rw [vqlsBorrowAncilla, dite_eq_left hn]
  exact (Finset.mem_sdiff.mp (Classical.choose_spec (vqlsBorrowAncilla_exists n hn g))).2

private lemma ctrlLiftCircuitWith_length_le {m : ℕ} (ctrl : Fin m)
    (bOf : QuantumInformation.ElementaryGate m → Fin m)
    (gs : List (QuantumInformation.ElementaryGate m)) :
    (QuantumInformation.ctrlLiftCircuitWith ctrl bOf gs).length ≤ 4 * gs.length := by
  induction gs with
  | nil => simp [QuantumInformation.ctrlLiftCircuitWith_def]
  | cons g gs ih =>
    let b := bOf g
    have hg : (QuantumInformation.ctrlLiftGate ctrl b g).length ≤ 4 := by
      cases g with
      | h _ | z _ => rw [QuantumInformation.ctrlLiftGate_def]; simp
      | x _ | cx _ _ _ =>
        rw [QuantumInformation.ctrlLiftGate_def]; dsimp only; split_ifs <;> simp
      | toffoli c₁ c₂ t _ _ =>
        have hc := QuantumInformation.barencoVChain_counts [ctrl, c₁, c₂] t [b]
        have hs := QuantumInformation.elemCount_sum_eq_length
          (QuantumInformation.barencoVChain [ctrl, c₁, c₂] t [b])
        rw [QuantumInformation.ctrlLiftGate_def]; dsimp only
        simp only [List.length_singleton] at hc; omega
    rw [QuantumInformation.ctrlLiftCircuitWith_def, List.flatMap_cons, List.length_append]
    change (QuantumInformation.ctrlLiftGate ctrl b g).length + _ ≤ _
    rw [QuantumInformation.ctrlLiftCircuitWith_def] at ih
    simp only [List.length_cons]; omega

/-- Controlled-$S_n$ circuit on `(n + 2)` qubits (`0` control, `1..n` system, `n + 1` ancilla). -/
noncomputable def ctrlIncCircuit (n : ℕ) : List (QuantumInformation.ElementaryGate (n + 2)) :=
  if h0 : n = 0 then []
  else if h1 : n = 1 then
    [.cx 0 (sysEmbed n ⟨0, by omega⟩) (sysEmbed_ne_zero n ⟨0, by omega⟩)]
  else if h2 : n = 2 then
    [.toffoli 0 (sysEmbed n ⟨1, by omega⟩) (sysEmbed n ⟨0, by omega⟩)
      (sysEmbed_ne_zero n ⟨0, by omega⟩)
      (sysEmbed_ne (n := n) (Fin.ne_of_val_ne (by change (1 : ℕ) ≠ 0; decide))),
     .cx 0 (sysEmbed n ⟨1, by omega⟩) (sysEmbed_ne_zero n ⟨1, by omega⟩)]
  else QuantumInformation.ctrlLiftCircuitWith 0 (vqlsBorrowAncilla n)
    (QuantumInformation.embedElemCircuit (sysAncEmbed n) (QuantumInformation.incrementCircuit n))

/-- Controlled-$S_n^\dagger$ circuit on `(n + 2)` qubits. -/
noncomputable def ctrlDecCircuit (n : ℕ) : List (QuantumInformation.ElementaryGate (n + 2)) :=
  if h0 : n = 0 then []
  else if h1 : n = 1 then
    [.cx 0 (sysEmbed n ⟨0, by omega⟩) (sysEmbed_ne_zero n ⟨0, by omega⟩)]
  else if h2 : n = 2 then
    [.cx 0 (sysEmbed n ⟨1, by omega⟩) (sysEmbed_ne_zero n ⟨1, by omega⟩),
     .toffoli 0 (sysEmbed n ⟨1, by omega⟩) (sysEmbed n ⟨0, by omega⟩)
      (sysEmbed_ne_zero n ⟨0, by omega⟩)
      (sysEmbed_ne (n := n) (Fin.ne_of_val_ne (by change (1 : ℕ) ≠ 0; decide)))]
  else QuantumInformation.ctrlLiftCircuitWith 0 (vqlsBorrowAncilla n)
    (QuantumInformation.embedElemCircuit (sysAncEmbed n) (QuantumInformation.decrementCircuit n))

private lemma ctrlIncDecCircuit_counts_aux (n : ℕ) (b : Bool) :
    let c := if b then ctrlIncCircuit n else ctrlDecCircuit n
    QuantumInformation.elemCountH c = 0 ∧ QuantumInformation.elemCountZ c = 0 ∧
      QuantumInformation.elemCountX c = 0 ∧ c.length ≤ 1200 * n := by
  intro c
  by_cases h0 : n = 0
  · subst h0; cases b <;> simp [c, ctrlIncCircuit, ctrlDecCircuit]
  · by_cases h1 : n = 1
    · subst h1; cases b <;> simp [c, ctrlIncCircuit, ctrlDecCircuit]
    · by_cases h2 : n = 2
      · subst h2; cases b <;> simp [c, ctrlIncCircuit, ctrlDecCircuit]
      · let base := if b then QuantumInformation.incrementCircuit n
          else QuantumInformation.decrementCircuit n
        have hlen : base.length ≤ 300 * n := by
          cases b
          · exact QuantumInformation.decrementCircuit_length_le n
          · exact QuantumInformation.incrementCircuit_length_le n
        have hceq : c = QuantumInformation.ctrlLiftCircuitWith 0 (vqlsBorrowAncilla n)
            (QuantumInformation.embedElemCircuit (sysAncEmbed n) base) := by
          cases b <;> simp [c, base, ctrlIncCircuit, ctrlDecCircuit, h0, h1, h2]
        have hc := QuantumInformation.ctrlLiftCircuitWith_counts (0 : Fin (n + 2))
          (vqlsBorrowAncilla n) (QuantumInformation.embedElemCircuit (sysAncEmbed n) base)
        have hl := ctrlLiftCircuitWith_length_le 0 (vqlsBorrowAncilla n)
          (QuantumInformation.embedElemCircuit (sysAncEmbed n) base)
        rw [QuantumInformation.embedElemCircuit_def, List.length_map] at hl
        rw [hceq]
        exact ⟨hc.1, hc.2.1, hc.2.2, by rw [QuantumInformation.embedElemCircuit_def]; omega⟩

theorem ctrlIncCircuit_counts (n : ℕ) :
    QuantumInformation.elemCountH (ctrlIncCircuit n) = 0 ∧
      QuantumInformation.elemCountZ (ctrlIncCircuit n) = 0 ∧
      QuantumInformation.elemCountX (ctrlIncCircuit n) = 0 ∧
      (ctrlIncCircuit n).length ≤ 1200 * n :=
  ctrlIncDecCircuit_counts_aux n true

theorem ctrlDecCircuit_counts (n : ℕ) :
    QuantumInformation.elemCountH (ctrlDecCircuit n) = 0 ∧
      QuantumInformation.elemCountZ (ctrlDecCircuit n) = 0 ∧
      QuantumInformation.elemCountX (ctrlDecCircuit n) = 0 ∧
      (ctrlDecCircuit n).length ≤ 1200 * n :=
  ctrlIncDecCircuit_counts_aux n false

private lemma sysAncEmbed_extend_apply (n : ℕ) (f : Fin (n + 1) → Bool) (x : Fin (n + 2) → Bool)
    (q : Fin (n + 2)) :
    Function.extend (sysAncEmbed n) f x q = Fin.cases (x 0) f q := by
  refine Fin.cases ?_ (fun i ↦ ?_) q
  · rw [Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ ↦ Fin.succ_ne_zero i hi)]; simp
  · change Function.extend (sysAncEmbed n) f x (sysAncEmbed n i) = _
    rw [(sysAncEmbed n).injective.extend_apply]; simp

/-- Exact computational-basis ket semantics of `ctrlIncCircuit n` and `ctrlDecCircuit n`. -/
theorem ctrlIncDecCircuit_ket (n : ℕ) (b : Bool) (x : Fin (n + 2) → Bool) :
    let base := if b then QuantumInformation.incrementCircuit n
      else QuantumInformation.decrementCircuit n
    let gs := QuantumInformation.embedElemCircuit (sysAncEmbed n) base
    let ctrl := if b then ctrlIncCircuit n else ctrlDecCircuit n
    QuantumInformation.elemCircuitUnitary ctrl (QuantumInformation.ket x) =
      if x 0 then QuantumInformation.elemCircuitUnitary gs (QuantumInformation.ket x)
      else QuantumInformation.ket x := by
  intro base gs ctrl
  have hcl_base : QuantumInformation.elemCircuitIsClassical base := by
    cases b <;> simp [base, QuantumInformation.incrementCircuit_isClassical,
      QuantumInformation.decrementCircuit_isClassical]
  have hcl_gs : QuantumInformation.elemCircuitIsClassical gs :=
    (QuantumInformation.elemCircuitIsClassical_embedElemCircuit _ _).mpr hcl_base
  have hcl_ctrl : QuantumInformation.elemCircuitIsClassical ctrl :=
    (QuantumInformation.elemCircuitIsClassical_iff_countH_countZ _).mpr
      ⟨(ctrlIncDecCircuit_counts_aux n b).1, (ctrlIncDecCircuit_counts_aux n b).2.1⟩
  by_cases h3 : 3 ≤ n
  · have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have hsupp : ∀ g ∈ gs, (0 : Fin (n + 2)) ∉ QuantumInformation.elemGateSupport g ∧
        vqlsBorrowAncilla n g ∉ QuantumInformation.elemGateSupport g ∧
        vqlsBorrowAncilla n g ≠ 0 := by
      intro g hg
      dsimp [gs] at hg; rw [QuantumInformation.embedElemCircuit_def, List.mem_map] at hg
      rcases hg with ⟨g₀, _, rfl⟩
      set eg := QuantumInformation.embedElemGate (sysAncEmbed n) g₀
      have hz : (0 : Fin (n + 2)) ∉ QuantumInformation.elemGateSupport eg := by
        rw [QuantumInformation.elemGateSupport_embedElemGate, Finset.mem_image]
        rintro ⟨i, _, hi⟩; exact Fin.succ_ne_zero i hi
      have hv := vqlsBorrowAncilla_mem h3 eg
      simp only [Finset.mem_insert, not_or] at hv
      exact ⟨hz, hv.2, hv.1⟩
    have hct : ctrl = QuantumInformation.ctrlLiftCircuitWith 0 (vqlsBorrowAncilla n) gs := by
      cases b <;> simp [ctrl, ctrlIncCircuit, ctrlDecCircuit, gs, base, h0, h1, h2]
    rw [QuantumInformation.elemCircuitUnitary_ket_of_isClassical hcl_ctrl, hct,
      QuantumInformation.ctrlLiftCircuitWith_elemCircuitEquiv hcl_gs hsupp x,
      QuantumInformation.elemCircuitUnitary_ket_of_isClassical hcl_gs]
    cases x 0 <;> rfl
  · rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · have hinc0 : QuantumInformation.incrementCircuit 0 = [] :=
        List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero
          (QuantumInformation.incrementCircuit_length_le 0))
      have hdec0 : QuantumInformation.decrementCircuit 0 = [] :=
        List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero
          (QuantumInformation.decrementCircuit_length_le 0))
      have hgs0 : gs = [] := by
        cases b <;> simp [gs, base, hinc0, hdec0, QuantumInformation.embedElemCircuit_nil]
      have hctrl0 : ctrl = [] := by cases b <;> simp [ctrl, ctrlIncCircuit, ctrlDecCircuit]
      simp [hgs0, hctrl0, QuantumInformation.elemCircuitUnitary_nil]
    · rw [QuantumInformation.elemCircuitUnitary_ket_of_isClassical hcl_ctrl,
        QuantumInformation.elemCircuitUnitary_ket_of_isClassical hcl_gs]
      dsimp only [gs]; rw [QuantumInformation.elemCircuitEquiv_embedElemCircuit]
      set y : Fin 2 → Bool := x ∘ sysAncEmbed 1
      have hy_anc : QuantumInformation.elemCircuitEquiv base y ⟨1, by decide⟩ =
          y ⟨1, by decide⟩ := by
        cases b
        · exact QuantumInformation.decrementCircuit_ancilla_invariant 1 y
        · exact QuantumInformation.incrementCircuit_ancilla_invariant 1 y
      have hy_bit : QuantumInformation.elemCircuitEquiv base y ⟨0, by decide⟩ =
          !y ⟨0, by decide⟩ := by
        have heq : QuantumInformation.qubitIndexEquiv 1
            (fun i : Fin 1 ↦ QuantumInformation.elemCircuitEquiv base y ⟨i.1,
              Nat.lt_succ_of_lt i.isLt⟩) =
            ⟨((QuantumInformation.qubitIndexEquiv 1
              (fun i : Fin 1 ↦ y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)).1 + 1) % 2,
              Nat.mod_lt _ (by decide)⟩ := by
          cases b
          · simpa [base] using QuantumInformation.decrementCircuit_equiv 1 y
          · simpa [base] using QuantumInformation.incrementCircuit_equiv 1 y
        have hval := congrArg Fin.val heq
        simp only [QuantumInformation.qubitIndexEquiv_def, Fin.sum_univ_one, Fin.val_zero,
          Nat.sub_self, tsub_zero, pow_zero] at hval
        cases hb0 : QuantumInformation.elemCircuitEquiv base y ⟨0, by decide⟩ <;>
          cases hy0 : y ⟨0, by decide⟩ <;> simp_all
      have hcl : ctrl = [.cx 0 (sysEmbed 1 ⟨0, by decide⟩)
          (sysEmbed_ne_zero 1 ⟨0, by decide⟩)] := by
        cases b <;> simp [ctrl, ctrlIncCircuit, ctrlDecCircuit]
      rw [hcl, QuantumInformation.elemCircuitEquiv_cons, QuantumInformation.elemCircuitEquiv_nil,
        Equiv.trans_refl, QuantumInformation.elemGateEquiv_cx]
      cases hx0 : x 0
      · simp
      · simp only [↓reduceIte]; congr 1; ext q; rw [sysAncEmbed_extend_apply]
        refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i ↦ i.elim0))) q
        · rw [QuantumInformation.bitFlip_ne _ (sysEmbed_ne_zero 1 _), Fin.cases_zero, hx0]
        · change QuantumInformation.bitFlip (⟨1, by decide⟩ : Fin 3) x ⟨1, by decide⟩ =
            Fin.cases (x 0) _ (Fin.succ ⟨0, by decide⟩)
          rw [QuantumInformation.bitFlip_same, Fin.cases_succ, hy_bit]; rfl
        · change QuantumInformation.bitFlip (⟨1, by decide⟩ : Fin 3) x ⟨2, by decide⟩ =
            Fin.cases (x 0) _ (Fin.succ ⟨1, by decide⟩)
          rw [QuantumInformation.bitFlip_ne _ (by decide), Fin.cases_succ, hy_anc]; rfl
    · rw [QuantumInformation.elemCircuitUnitary_ket_of_isClassical hcl_ctrl,
        QuantumInformation.elemCircuitUnitary_ket_of_isClassical hcl_gs]
      dsimp only [gs]; rw [QuantumInformation.elemCircuitEquiv_embedElemCircuit]
      set y : Fin 3 → Bool := x ∘ sysAncEmbed 2
      have hy_anc : QuantumInformation.elemCircuitEquiv base y 2 = y 2 := by
        cases b
        · exact QuantumInformation.decrementCircuit_ancilla_invariant 2 y
        · exact QuantumInformation.incrementCircuit_ancilla_invariant 2 y
      have hbits : (if b then (QuantumInformation.elemCircuitEquiv base y 0 = xor (x 1) (x 2) ∧
            QuantumInformation.elemCircuitEquiv base y 1 = !(x 2))
          else (QuantumInformation.elemCircuitEquiv base y 0 = xor (x 1) (!(x 2)) ∧
            QuantumInformation.elemCircuitEquiv base y 1 = !(x 2))) := by
        change (if b then (_ = xor (y 0) (y 1) ∧ _ = !(y 1))
          else (_ = xor (y 0) (!(y 1)) ∧ _ = !(y 1)))
        cases b
        · have hval := congrArg Fin.val (QuantumInformation.decrementCircuit_equiv 2 y)
          simp only [QuantumInformation.qubitIndexEquiv_def, Fin.sum_univ_two, Fin.val_zero,
            Fin.val_one] at hval
          cases ho : QuantumInformation.elemCircuitEquiv (QuantumInformation.decrementCircuit 2) y
              0 <;>
            cases hi : QuantumInformation.elemCircuitEquiv (QuantumInformation.decrementCircuit 2) y
              1 <;>
            cases h0 : y 0 <;> cases h1 : y 1 <;> simp_all [base]
        · have hval := congrArg Fin.val (QuantumInformation.incrementCircuit_equiv 2 y)
          simp only [QuantumInformation.qubitIndexEquiv_def, Fin.sum_univ_two, Fin.val_zero,
            Fin.val_one] at hval
          cases ho : QuantumInformation.elemCircuitEquiv (QuantumInformation.incrementCircuit 2) y
              0 <;>
            cases hi : QuantumInformation.elemCircuitEquiv (QuantumInformation.incrementCircuit 2) y
              1 <;>
            cases h0 : y 0 <;> cases h1 : y 1 <;> simp_all [base]
      cases hx0 : x 0
      · have hctrl0 : QuantumInformation.elemCircuitEquiv ctrl x = x := by
          cases b <;>
            simp [ctrl, ctrlIncCircuit, ctrlDecCircuit, QuantumInformation.elemCircuitEquiv_cons,
              QuantumInformation.elemCircuitEquiv_nil, QuantumInformation.elemGateEquiv_cx,
              QuantumInformation.elemGateEquiv_toffoli, hx0]
        rw [hctrl0]; simp
      · simp only [↓reduceIte]; congr 1; ext q; rw [sysAncEmbed_extend_apply]
        have hne21 : (2 : Fin 4) ≠ 1 := by decide
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hbits
          have hcl : ctrl = [.cx 0 2 (by decide), .toffoli 0 2 1 (by decide) hne21] := by
            simp [ctrl, ctrlDecCircuit, Fin.ext_iff]
          rw [hcl, QuantumInformation.elemCircuitEquiv_cons,
            QuantumInformation.elemCircuitEquiv_cons, QuantumInformation.elemCircuitEquiv_nil,
            Equiv.trans_refl, Equiv.trans_apply, QuantumInformation.elemGateEquiv_cx,
            QuantumInformation.elemGateEquiv_toffoli, ite_eq_left hx0]
          have hbf0 : QuantumInformation.bitFlip (2 : Fin 4) x 0 = true := by
            rw [QuantumInformation.bitFlip_ne _ (by decide), hx0]
          rw [hbf0, QuantumInformation.bitFlip_same, Bool.true_and]
          refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i ↦ i.elim0)))) q
          · cases x 2 <;> simp [QuantumInformation.bitFlip_eval, hx0]
          · rw [Fin.cases_succ]
            cases hx2 : x 2 <;> cases hx1 : x 1 <;>
              simp [QuantumInformation.bitFlip_eval, hx1, hx2, hbits.1]
          · rw [Fin.cases_succ]
            cases hx2 : x 2 <;> simp [QuantumInformation.bitFlip_eval, hx2, hbits.2]
          · rw [Fin.cases_succ]
            cases hx2 : x 2 <;> simp [QuantumInformation.bitFlip_eval, hy_anc, y]
        · simp only [↓reduceIte] at hbits
          have hcl : ctrl = [.toffoli 0 2 1 (by decide) hne21, .cx 0 2 (by decide)] := by
            simp [ctrl, ctrlIncCircuit, Fin.ext_iff]
          rw [hcl, QuantumInformation.elemCircuitEquiv_cons,
            QuantumInformation.elemCircuitEquiv_cons, QuantumInformation.elemCircuitEquiv_nil,
            Equiv.trans_refl, Equiv.trans_apply, QuantumInformation.elemGateEquiv_toffoli,
            QuantumInformation.elemGateEquiv_cx, hx0, Bool.true_and]
          refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i ↦ i.elim0)))) q
          · cases hx2 : x 2 <;> simp [QuantumInformation.bitFlip_eval, hx0]
          · rw [Fin.cases_succ]
            cases hx2 : x 2 <;> cases hx1 : x 1 <;>
              simp [QuantumInformation.bitFlip_eval, hx0, hx1, hx2, hbits.1]
          · rw [Fin.cases_succ]
            cases hx2 : x 2 <;> simp [QuantumInformation.bitFlip_eval, hx0, hx2, hbits.2]
          · rw [Fin.cases_succ]
            cases hx2 : x 2 <;> simp [QuantumInformation.bitFlip_eval, hx0, hy_anc, y]

private lemma ctrlIncDecCircuit_acts_aux (n : ℕ) (b : Bool) :
    ActsCtrlOnMinusAnc
      (QuantumInformation.elemCircuitUnitary (if b then ctrlIncCircuit n else ctrlDecCircuit n))
      (if b then incMat n else decMat n) := by
  let base := if b then QuantumInformation.incrementCircuit n
    else QuantumInformation.decrementCircuit n
  let ctrl := if b then ctrlIncCircuit n else ctrlDecCircuit n
  let d : ℕ := if b then 1 else 2 ^ n - 1
  have hcl_base : QuantumInformation.elemCircuitIsClassical base := by
    cases b <;> simp [base, QuantumInformation.incrementCircuit_isClassical,
      QuantumInformation.decrementCircuit_isClassical]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [ketMinusAnc_def, map_smul, map_sub]
    have h0 := ctrlIncDecCircuit_ket n b (vqlsBits false x false)
    have h1 := ctrlIncDecCircuit_ket n b (vqlsBits false x true)
    simp only [vqlsBits_zero, Bool.false_eq_true, ↓reduceIte] at h0 h1
    rw [h0, h1]
  · let k := QuantumInformation.qubitIndexEquiv n x
    let k' : Fin (2 ^ n) := ⟨(k.1 + d) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
    let y : Fin n → Bool := (QuantumInformation.qubitIndexEquiv n).symm k'
    have hbase_eq : ∀ g : Bool,
        QuantumInformation.elemCircuitEquiv base (ancillaExtendBool x g) =
          ancillaExtendBool y g := fun g ↦ by
      have hanc : QuantumInformation.elemCircuitEquiv base (ancillaExtendBool x g)
          (Fin.last n) = g := by
        have hi : QuantumInformation.elemCircuitEquiv base (ancillaExtendBool x g)
            ⟨n, Nat.lt_succ_self n⟩ = ancillaExtendBool x g ⟨n, Nat.lt_succ_self n⟩ := by
          cases b
          · exact QuantumInformation.decrementCircuit_ancilla_invariant n _
          · exact QuantumInformation.incrementCircuit_ancilla_invariant n _
        exact hi.trans (ancillaExtendBool_last x g)
      have hsys : (fun i : Fin n ↦ QuantumInformation.elemCircuitEquiv base
          (ancillaExtendBool x g) ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) = y := by
        apply (QuantumInformation.qubitIndexEquiv n).injective
        have harg : (fun i : Fin n ↦ ancillaExtendBool x g ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) =
            x := funext fun i ↦ ancillaExtendBool_castSucc x g i
        have heq : QuantumInformation.qubitIndexEquiv n (fun i : Fin n ↦
            QuantumInformation.elemCircuitEquiv base (ancillaExtendBool x g)
              ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) = k' := by
          cases b
          · simpa [base, d, k, k', harg] using
              QuantumInformation.decrementCircuit_equiv n (ancillaExtendBool x g)
          · simpa [base, d, k, k', harg] using
              QuantumInformation.incrementCircuit_equiv n (ancillaExtendBool x g)
        simpa [y] using heq
      ext q; refine Fin.lastCases ?_ (fun i ↦ ?_) q
      · rw [ancillaExtendBool_last]; exact hanc
      · rw [ancillaExtendBool_castSucc]; exact congrFun hsys i
    have hket : ∀ g : Bool,
        QuantumInformation.elemCircuitUnitary ctrl (QuantumInformation.ket (vqlsBits true x g)) =
          QuantumInformation.ket (vqlsBits true y g) := fun g ↦ by
      have hk := ctrlIncDecCircuit_ket n b (vqlsBits true x g)
      simp only [vqlsBits_zero, ↓reduceIte] at hk; rw [hk]
      change QuantumInformation.elemCircuitUnitary
          (QuantumInformation.embedElemCircuit (sysAncEmbed n) base)
          (QuantumInformation.ket (vqlsBits true x g)) = _
      rw [QuantumInformation.embedElemCircuit_ket_of_isClassical _ hcl_base,
        vqlsBits_comp_sysAncEmbed, hbase_eq g, extend_sysAncEmbed_vqlsBits]
    have hM : ∀ z : Fin n → Bool,
        (if b then incMat n else decMat n) (QuantumInformation.qubitIndexEquiv n z) k =
          if z = y then 1 else 0 := fun z ↦ by
      have hp := Nat.two_pow_pos n
      have hiff : z = y ↔ (QuantumInformation.qubitIndexEquiv n z).1 = (k.1 + d) % 2 ^ n := by
        rw [show y = (QuantumInformation.qubitIndexEquiv n).symm k' from rfl,
          Equiv.eq_symm_apply, Fin.ext_iff]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, decMat_apply]
        have hmod : k.1 = ((QuantumInformation.qubitIndexEquiv n z).1 + 1) % 2 ^ n ↔ z = y := by
          rw [hiff]; simp only [d, Bool.false_eq_true, ↓reduceIte]
          have hx := k.isLt; have hz := (QuantumInformation.qubitIndexEquiv n z).isLt
          constructor <;> intro h
          · rw [h, Nat.mod_add_mod,
              show (QuantumInformation.qubitIndexEquiv n z).1 + 1 + (2 ^ n - 1) =
                (QuantumInformation.qubitIndexEquiv n z).1 + 2 ^ n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hz]
          · rw [h, Nat.mod_add_mod, show k.1 + (2 ^ n - 1) + 1 = k.1 + 2 ^ n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        simp [hmod]
      · simp only [↓reduceIte, incMat_apply]; simp [hiff, d]
    rw [ketMinusAnc_def, map_smul, map_sub, hket false, hket true, ← ketMinusAnc_def,
      Finset.sum_eq_single y]
    · rw [hM y, ite_eq_left rfl, one_smul]
    · intro z _ hzy; rw [hM z, ite_eq_right hzy, zero_smul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))

theorem ctrlIncCircuit_acts (n : ℕ) :
    ActsCtrlOnMinusAnc (QuantumInformation.elemCircuitUnitary (ctrlIncCircuit n)) (incMat n) := by
  simpa using ctrlIncDecCircuit_acts_aux n true

theorem ctrlDecCircuit_acts (n : ℕ) :
    ActsCtrlOnMinusAnc (QuantumInformation.elemCircuitUnitary (ctrlDecCircuit n)) (decMat n) := by
  simpa using ctrlIncDecCircuit_acts_aux n false

/-- Direct `mczCircuit` variant for controlled-$Z_j$ on `(n + 2)` qubits. -/
noncomputable def ctrlZSiteMczCircuit (n : ℕ) (j : Fin n) :
    List (QuantumInformation.ElementaryGate (n + 2)) :=
  QuantumInformation.mczCircuit {0, sysEmbed n j} (sysEmbed n j) (Fin.last (n + 1))

theorem ctrlZSiteMczCircuit_spec (n : ℕ) (j : Fin n) :
    QuantumInformation.elemCircuitUnitary (ctrlZSiteMczCircuit n j) =
      QuantumInformation.multiControlledZ ({0, sysEmbed n j} : Finset (Fin (n + 2))) ∧
      QuantumInformation.elemCountH (ctrlZSiteMczCircuit n j) ≤ 2 ∧
      QuantumInformation.elemCountZ (ctrlZSiteMczCircuit n j) ≤ 1 ∧
      QuantumInformation.elemCountX (ctrlZSiteMczCircuit n j) = 0 ∧
      QuantumInformation.elemCountCX (ctrlZSiteMczCircuit n j) ≤ 1 ∧
      QuantumInformation.elemCountToffoli (ctrlZSiteMczCircuit n j) ≤ 8 * (n + 2) + 16 :=
  ⟨QuantumInformation.mczCircuit_elemCircuitUnitary (by simp)
      (fun h ↦ by have : ({0, sysEmbed n j} : Finset (Fin (n + 2))).card ≤ 2 :=
        Finset.card_le_two; omega),
    QuantumInformation.mczCircuit_countH_le _ _ _, QuantumInformation.mczCircuit_countZ_le _ _ _,
    QuantumInformation.mczCircuit_countX _ _ _, QuantumInformation.mczCircuit_countCX_le _ _ _,
    QuantumInformation.mczCircuit_countToffoli_le _ _ _⟩

/-- Control set $\{0\} \cup \{2, \dots, n\}$ for controlled-$(I \otimes C_{n-1}(Z))$ on
`(n + 2)` qubits. -/
def ctrlCkzSet (n : ℕ) : Finset (Fin (n + 2)) :=
  insert 0 (Finset.univ.image fun k : Fin (n - 1) ↦ ⟨k.1 + 2, by omega⟩)

/-- Direct `mczCircuit` variant for controlled-$(I \otimes C_{n-1}(Z))$ ($n \ge 2$). -/
noncomputable def ctrlCkzMczCircuit (n : ℕ) :
    List (QuantumInformation.ElementaryGate (n + 2)) :=
  QuantumInformation.mczCircuit (ctrlCkzSet n) ⟨n, by omega⟩ (Fin.last (n + 1))

theorem ctrlCkzMczCircuit_spec {n : ℕ} (hn : 2 ≤ n) :
    QuantumInformation.elemCircuitUnitary (ctrlCkzMczCircuit n) =
      QuantumInformation.multiControlledZ (ctrlCkzSet n) ∧
      QuantumInformation.elemCountH (ctrlCkzMczCircuit n) ≤ 2 ∧
      QuantumInformation.elemCountZ (ctrlCkzMczCircuit n) ≤ 1 ∧
      QuantumInformation.elemCountX (ctrlCkzMczCircuit n) = 0 ∧
      QuantumInformation.elemCountCX (ctrlCkzMczCircuit n) ≤ 1 ∧
      QuantumInformation.elemCountToffoli (ctrlCkzMczCircuit n) ≤ 8 * (n + 2) + 16 := by
  have ht : (⟨n, by omega⟩ : Fin (n + 2)) ∈ ctrlCkzSet n :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨n - 2, by omega⟩, Finset.mem_univ _,
      Fin.ext (by simp; omega)⟩)
  have hb : Fin.last (n + 1) ∉ ctrlCkzSet n := by
    simp only [ctrlCkzSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      not_or, not_exists, Fin.ext_iff, Fin.val_last, Fin.val_zero]
    exact ⟨by omega, fun k hk ↦ by omega⟩
  exact ⟨QuantumInformation.mczCircuit_elemCircuitUnitary ht (fun _ ↦ hb),
    QuantumInformation.mczCircuit_countH_le _ _ _, QuantumInformation.mczCircuit_countZ_le _ _ _,
    QuantumInformation.mczCircuit_countX _ _ _, QuantumInformation.mczCircuit_countCX_le _ _ _,
    QuantumInformation.mczCircuit_countToffoli_le _ _ _⟩

/-- Phase-kickback realization of `multiControlledZ C` using work ancilla `t` prepared in
$|-\rangle = H X |0\rangle$ and uncomputed via $X H$. -/
noncomputable def phaseKickbackCircuit {m : ℕ} (C : Finset (Fin m)) (t b : Fin m) :
    List (QuantumInformation.ElementaryGate m) :=
  [.x t, .h t] ++ QuantumInformation.barencoSingleAncilla C t b ++ [.h t, .x t]

theorem phaseKickbackCircuit_spec {m : ℕ} {C : Finset (Fin m)} {t b : Fin m}
    (ht : t ∉ C) (hb : 3 ≤ C.card → b ∉ insert t C) :
    QuantumInformation.elemCountH (phaseKickbackCircuit C t b) = 2 ∧
      QuantumInformation.elemCountZ (phaseKickbackCircuit C t b) = 0 ∧
      QuantumInformation.elemCountX (phaseKickbackCircuit C t b) ≤ 3 ∧
      QuantumInformation.elemCountCX (phaseKickbackCircuit C t b) ≤ 1 ∧
      QuantumInformation.elemCountToffoli (phaseKickbackCircuit C t b) ≤ 8 * m + 16 ∧
      (∀ x : Fin m → Bool, x t = false →
        QuantumInformation.elemCircuitUnitary (phaseKickbackCircuit C t b)
          (QuantumInformation.ket x) =
          QuantumInformation.multiControlledZ C (QuantumInformation.ket x)) := by
  have hc := QuantumInformation.barencoSingleAncilla_counts C t b
  have hcx := QuantumInformation.barencoSingleAncilla_countCX_le C t b
  have hccx := QuantumInformation.barencoSingleAncilla_countToffoli_le C t b
  refine ⟨by simp [phaseKickbackCircuit, hc.1], by simp [phaseKickbackCircuit, hc.2.1],
    by simp [phaseKickbackCircuit]; split_ifs at hc <;> omega,
    by simpa [phaseKickbackCircuit] using hcx, by simpa [phaseKickbackCircuit] using hccx, ?_⟩
  intro x hxt
  have hmcx := QuantumInformation.barencoSingleAncilla_elemCircuitUnitary ht hb
  have hhad := QuantumInformation.hadamardOp_trans_multiControlledX_trans_hadamardOp ht
  simp only [phaseKickbackCircuit, QuantumInformation.elemCircuitUnitary_append,
    QuantumInformation.elemCircuitUnitary_cons, QuantumInformation.elemCircuitUnitary_nil,
    QuantumInformation.elemGateUnitary_x, QuantumInformation.elemGateUnitary_h,
    LinearIsometryEquiv.trans_refl, LinearIsometryEquiv.trans_apply, hmcx]
  have hmid : QuantumInformation.hadamardOp t
      (QuantumInformation.multiControlledX ht (Finset.notMem_empty t)
        (QuantumInformation.hadamardOp t
          (QuantumInformation.pauliXLinearIsometryEquiv t (QuantumInformation.ket x)))) =
      QuantumInformation.multiControlledZ (insert t C)
        (QuantumInformation.pauliXLinearIsometryEquiv t (QuantumInformation.ket x)) := by
    simpa [LinearIsometryEquiv.trans_apply] using congrArg
      (fun U : QuantumInformation.QubitSpace m ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace m ↦
        U (QuantumInformation.pauliXLinearIsometryEquiv t (QuantumInformation.ket x))) hhad
  rw [hmid, QuantumInformation.pauliXLinearIsometryEquiv_ket,
    QuantumInformation.multiControlledZ_ket, QuantumInformation.multiControlledZ_ket, map_smul,
    QuantumInformation.pauliXLinearIsometryEquiv_ket, QuantumInformation.bitFlip_bitFlip]
  congr 1; apply if_congr _ rfl rfl
  simp only [Finset.mem_insert, forall_eq_or_imp, QuantumInformation.bitFlip_same, hxt,
    Bool.not_false, true_and]
  exact forall₂_congr fun c hc' ↦ by
    rw [QuantumInformation.bitFlip_ne x (ne_of_mem_of_not_mem hc' ht)]

/-- Controlled-$Z_j$ via phase-kickback on work ancilla `n + 1` ($2$ Hadamards, $1$ Toffoli). -/
noncomputable def ctrlZSiteKickbackCircuit (n : ℕ) (j : Fin n) :
    List (QuantumInformation.ElementaryGate (n + 2)) :=
  phaseKickbackCircuit {0, sysEmbed n j} (Fin.last (n + 1)) ⟨1, by omega⟩

/-- Controlled-$(I \otimes C_{n-1}(Z))$ via phase-kickback on work ancilla `n + 1`
($2$ Hadamards when $n \ge 2$; $[Z_0]$ when $n = 1$). -/
noncomputable def ctrlCkzKickbackCircuit (n : ℕ) :
    List (QuantumInformation.ElementaryGate (n + 2)) :=
  if 2 ≤ n then phaseKickbackCircuit (ctrlCkzSet n) (Fin.last (n + 1)) ⟨1, by omega⟩ else [.z 0]

private lemma actsCtrlOnMinusAnc_of_ancFlip {n : ℕ}
    {U : QuantumInformation.QubitSpace (n + 2) ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace (n + 2)}
    (P : (Fin n → Bool) → Bool)
    (hket : ∀ (a : Bool) (x : Fin n → Bool) (g : Bool),
      U (QuantumInformation.ket (vqlsBits a x g)) =
        QuantumInformation.ket (vqlsBits a x (if a && P x then !g else g)))
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hM : ∀ x y : Fin n → Bool,
      M (QuantumInformation.qubitIndexEquiv n y) (QuantumInformation.qubitIndexEquiv n x) =
        if y = x then (if P x then -1 else 1) else 0) :
    ActsCtrlOnMinusAnc U M := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [ketMinusAnc_def, map_smul, map_sub, hket false x false, hket false x true]; simp
  · rw [ketMinusAnc_def, map_smul, map_sub, hket true x false, hket true x true,
      Finset.sum_eq_single x]
    · rw [hM x x, ite_eq_left rfl]
      cases hPx : P x
      · simp [ketMinusAnc_def]
      · simp [ketMinusAnc_def, sub_eq_add_neg, add_comm]
    · intro y _ hyx; rw [hM x y, ite_eq_right hyx, zero_smul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))

theorem ctrlZSiteToffoli_acts {n : ℕ} (j : Fin n) :
    ActsCtrlOnMinusAnc
      (QuantumInformation.elemCircuitUnitary
        [.toffoli 0 (sysEmbed n j) (Fin.last (n + 1)) (Fin.ne_of_val_ne (by simp))
          (Fin.ne_of_val_ne (by change (j.1 + 1 : ℕ) ≠ n + 1; have := j.isLt; omega))])
      (pauliZSite n j) := by
  refine actsCtrlOnMinusAnc_of_ancFlip (fun x ↦ x j) (fun a x g ↦ ?_) (pauliZSite n j) ?_
  · simp only [QuantumInformation.elemCircuitUnitary_cons,
      QuantumInformation.elemCircuitUnitary_nil, LinearIsometryEquiv.trans_refl,
      QuantumInformation.elemGateUnitary_toffoli, QuantumInformation.toffoliOp_ket,
      vqlsBits_zero, vqlsBits_sysEmbed]
    cases a && x j <;> simp [bitFlip_last_vqlsBits]
  · intro x y; rw [pauliZSite_apply]
    by_cases hyx : y = x
    · subst y
      have hbit : x j = decide (((QuantumInformation.qubitIndexEquiv n x).1 /
          2 ^ (n - 1 - j.1)) % 2 = 1) := by
        have h := QuantumInformation.qubitIndexEquiv_symm_testBit n
          (QuantumInformation.qubitIndexEquiv n x) j
        rw [Equiv.symm_apply_apply, Nat.testBit_eq_decide_div_mod_eq] at h
        exact h
      rw [ite_eq_left rfl, ite_eq_left rfl, hbit]
      by_cases hmod : ((QuantumInformation.qubitIndexEquiv n x).1 /
          2 ^ (n - 1 - j.1)) % 2 = 1 <;> simp [hmod]
    · rw [ite_eq_right ((QuantumInformation.qubitIndexEquiv n).injective.ne hyx),
        ite_eq_right hyx]

private lemma ctrlNegPhase_acts (n : ℕ) :
    ActsCtrlOnMinusAnc
      (QuantumInformation.elemCircuitUnitary
        [.cx 0 (Fin.last (n + 1)) (Fin.ne_of_val_ne (by simp))])
      (-1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  refine actsCtrlOnMinusAnc_of_ancFlip (fun _ ↦ true) (fun a x g ↦ ?_) (-1) ?_
  · simp only [QuantumInformation.elemCircuitUnitary_cons,
      QuantumInformation.elemCircuitUnitary_nil, LinearIsometryEquiv.trans_refl,
      QuantumInformation.elemGateUnitary_cx, QuantumInformation.cnotOp_ket, vqlsBits_zero,
      Bool.and_true]
    cases a <;> simp [bitFlip_last_vqlsBits]
  · intro x y; rw [Matrix.neg_apply, Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [ite_eq_right ((QuantumInformation.qubitIndexEquiv n).injective.ne hyx),
        ite_eq_right hyx, neg_zero]

/-! ### 3. Repaired $Z$-Free, $H$-Free Controlled LCU Circuit Family -/

/-- Lift an $n$-qubit system circuit `gs` to a controlled circuit on `(n + 2)` qubits with control
qubit `0` and borrowed ancilla `Fin.last (n + 1)`. -/
noncomputable def ctrlSysLift (n : ℕ) (gs : List (QuantumInformation.ElementaryGate n)) :
    List (QuantumInformation.ElementaryGate (n + 2)) :=
  QuantumInformation.ctrlLiftCircuit 0 (Fin.last (n + 1))
    (QuantumInformation.embedElemCircuit (sysEmbed n) gs)

private lemma elemCounts_append {m : ℕ} {gs₁ gs₂ : List (QuantumInformation.ElementaryGate m)}
    {b₁ b₂ : ℕ}
    (h₁ : QuantumInformation.elemCountH gs₁ = 0 ∧ QuantumInformation.elemCountZ gs₁ = 0 ∧
      QuantumInformation.elemCountX gs₁ = 0 ∧ gs₁.length ≤ b₁)
    (h₂ : QuantumInformation.elemCountH gs₂ = 0 ∧ QuantumInformation.elemCountZ gs₂ = 0 ∧
      QuantumInformation.elemCountX gs₂ = 0 ∧ gs₂.length ≤ b₂) :
    QuantumInformation.elemCountH (gs₁ ++ gs₂) = 0 ∧
      QuantumInformation.elemCountZ (gs₁ ++ gs₂) = 0 ∧
      QuantumInformation.elemCountX (gs₁ ++ gs₂) = 0 ∧
      (gs₁ ++ gs₂).length ≤ b₁ + b₂ := by
  simp only [QuantumInformation.elemCountH_append, QuantumInformation.elemCountZ_append,
    QuantumInformation.elemCountX_append, List.length_append, h₁.1, h₁.2.1, h₁.2.2.1,
    h₂.1, h₂.2.1, h₂.2.2.1]
  exact ⟨trivial, trivial, trivial, by omega⟩

private lemma ctrlSysLift_counts (n : ℕ) (gs : List (QuantumInformation.ElementaryGate n)) :
    QuantumInformation.elemCountH (ctrlSysLift n gs) = 0 ∧
      QuantumInformation.elemCountZ (ctrlSysLift n gs) = 0 ∧
      QuantumInformation.elemCountX (ctrlSysLift n gs) = 0 ∧
      (ctrlSysLift n gs).length ≤ 4 * gs.length := by
  refine ⟨QuantumInformation.ctrlLiftCircuit_countH _ _ _,
    QuantumInformation.ctrlLiftCircuit_countZ _ _ _,
    QuantumInformation.ctrlLiftCircuit_countX _ _ _,
    (QuantumInformation.ctrlLiftCircuit_length_le _ _ _).trans ?_⟩
  rw [QuantumInformation.embedElemCircuit_def, List.length_map]

private lemma ctrlSysLift_acts {n : ℕ} (gs : List (QuantumInformation.ElementaryGate n))
    (hcl : QuantumInformation.elemCircuitIsClassical gs)
    {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hM : QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemCircuitUnitary gs).toLinearMap = M) :
    ActsCtrlOnMinusAnc (QuantumInformation.elemCircuitUnitary (ctrlSysLift n gs)) M := by
  have hcl_e : QuantumInformation.elemCircuitIsClassical
      (QuantumInformation.embedElemCircuit (sysEmbed n) gs) :=
    (QuantumInformation.elemCircuitIsClassical_embedElemCircuit _ _).mpr hcl
  have hbc : Fin.last (n + 1) ≠ (0 : Fin (n + 2)) := Fin.ne_of_val_ne (by simp)
  have hsupp : ∀ g ∈ QuantumInformation.embedElemCircuit (sysEmbed n) gs,
      (0 : Fin (n + 2)) ∉ QuantumInformation.elemGateSupport g ∧
      Fin.last (n + 1) ∉ QuantumInformation.elemGateSupport g := by
    intro g hg; rw [QuantumInformation.embedElemCircuit_def, List.mem_map] at hg
    rcases hg with ⟨g₀, _, rfl⟩
    rw [QuantumInformation.elemGateSupport_embedElemGate, Finset.mem_image, Finset.mem_image]
    exact ⟨fun ⟨i, _, hi⟩ ↦ sysEmbed_ne_zero n i hi.symm,
      fun ⟨i, _, hi⟩ ↦ sysEmbed_ne_last n i hi⟩
  have hket : ∀ (a : Bool) (x : Fin n → Bool) (g : Bool),
      QuantumInformation.elemCircuitUnitary (ctrlSysLift n gs)
        (QuantumInformation.ket (vqlsBits a x g)) =
      if a then QuantumInformation.ket (vqlsBits true (QuantumInformation.elemCircuitEquiv gs x) g)
      else QuantumInformation.ket (vqlsBits false x g) := fun a x g ↦ by
    rw [ctrlSysLift, QuantumInformation.ctrlLiftCircuit_ket hcl_e hbc hsupp, vqlsBits_zero]
    cases a
    · simp
    · simp only [↓reduceIte]; rw [QuantumInformation.embedElemCircuit_ket_of_isClassical _ hcl]
      have hcomp : vqlsBits true x g ∘ sysEmbed n = x :=
        funext fun i ↦ vqlsBits_sysEmbed true x g i
      rw [hcomp, extend_sysEmbed_vqlsBits]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [ketMinusAnc_def, map_smul, map_sub, hket false x false, hket false x true]; simp
  · rw [ketMinusAnc_def, map_smul, map_sub, hket true x false, hket true x true]
    simp only [↓reduceIte, ← ketMinusAnc_def]
    rw [Finset.sum_eq_single (QuantumInformation.elemCircuitEquiv gs x)]
    · rw [← hM, qubitOpToMatrix_of_isClassical hcl, Equiv.symm_apply_apply, ite_eq_left rfl,
        one_smul]
    · intro y _ hy
      rw [← hM, qubitOpToMatrix_of_isClassical hcl, Equiv.symm_apply_apply,
        ite_eq_right ((QuantumInformation.qubitIndexEquiv n).injective.ne hy), zero_smul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- $Z$-free, $H$-free phase-kickback circuit for controlled-$(I \otimes C_{n-1}(Z))$ on the
$|-\rangle$ ancilla (`n ≥ 2` via `barencoSingleAncilla`; `n = 1` via a single `cx`). -/
noncomputable def ctrlIdKronCkzBody (n : ℕ) : List (QuantumInformation.ElementaryGate (n + 2)) :=
  if 2 ≤ n then
    QuantumInformation.barencoSingleAncilla (ctrlCkzSet n) (Fin.last (n + 1)) ⟨1, by omega⟩
  else [.cx 0 (Fin.last (n + 1)) (Fin.ne_of_val_ne (by simp))]

private lemma ctrlIdKronCkzBody_counts (n : ℕ) :
    QuantumInformation.elemCountH (ctrlIdKronCkzBody n) = 0 ∧
      QuantumInformation.elemCountZ (ctrlIdKronCkzBody n) = 0 ∧
      QuantumInformation.elemCountX (ctrlIdKronCkzBody n) = 0 ∧
      (ctrlIdKronCkzBody n).length ≤ 8 * n + 34 := by
  by_cases h2 : 2 ≤ n
  · rw [ctrlIdKronCkzBody, ite_eq_left h2]
    obtain ⟨hH, hZ, hX, hCX⟩ := QuantumInformation.barencoSingleAncilla_counts
      (ctrlCkzSet n) (Fin.last (n + 1)) ⟨1, by omega⟩
    have hsum := QuantumInformation.elemCount_sum_eq_length
      (QuantumInformation.barencoSingleAncilla (ctrlCkzSet n) (Fin.last (n + 1)) ⟨1, by omega⟩)
    have ht := QuantumInformation.barencoSingleAncilla_countToffoli_le
      (ctrlCkzSet n) (Fin.last (n + 1)) ⟨1, by omega⟩
    have hne : ctrlCkzSet n ≠ ∅ := Finset.insert_ne_empty _ _
    rw [ite_eq_right hne] at hX
    refine ⟨hH, hZ, hX, ?_⟩; split_ifs at hCX <;> omega
  · rw [ctrlIdKronCkzBody, ite_eq_right h2]; simp

private lemma ctrlIdKronCkzBody_acts {n : ℕ} (hn : 1 ≤ n) :
    ActsCtrlOnMinusAnc (QuantumInformation.elemCircuitUnitary (ctrlIdKronCkzBody n))
      (idKronCkz n) := by
  by_cases h2 : 2 ≤ n
  · have ht : Fin.last (n + 1) ∉ ctrlCkzSet n := by
      simp only [ctrlCkzSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        not_or, not_exists, Fin.ext_iff, Fin.val_last, Fin.val_zero]
      exact ⟨by omega, fun k hk ↦ by omega⟩
    have hb : 3 ≤ (ctrlCkzSet n).card →
        (⟨1, by omega⟩ : Fin (n + 2)) ∉ insert (Fin.last (n + 1)) (ctrlCkzSet n) := fun _ ↦ by
      simp only [ctrlCkzSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        not_or, not_exists, Fin.ext_iff, Fin.val_last, Fin.val_zero]
      exact ⟨by omega, by omega, fun k hk ↦ by omega⟩
    have hu : QuantumInformation.elemCircuitUnitary (ctrlIdKronCkzBody n) =
        QuantumInformation.multiControlledX (pos := ctrlCkzSet n) (neg := ∅) ht
          (Finset.notMem_empty _) := by
      rw [ctrlIdKronCkzBody, ite_eq_left h2]
      exact QuantumInformation.barencoSingleAncilla_elemCircuitUnitary ht hb
    let P : (Fin n → Bool) → Bool := fun x ↦
      decide ((QuantumInformation.qubitIndexEquiv n x).1 % 2 ^ (n - 1) + 1 = 2 ^ (n - 1))
    have hP_iff : ∀ x : Fin n → Bool,
        (∀ k : Fin (n - 1), x ⟨k.1 + 1, by omega⟩ = true) ↔ P x = true := fun x ↦ by
      dsimp only [P]; rw [decide_eq_true_eq]
      have hpow : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
      have hmlt := Nat.mod_lt (QuantumInformation.qubitIndexEquiv n x).1 (Nat.two_pow_pos (n - 1))
      have htb : ∀ q : Fin n, x q =
          (QuantumInformation.qubitIndexEquiv n x).1.testBit (n - 1 - q.1) := fun q ↦ by
        have h := QuantumInformation.qubitIndexEquiv_symm_testBit n
          (QuantumInformation.qubitIndexEquiv n x) q
        rwa [Equiv.symm_apply_apply] at h
      constructor
      · intro hx
        have hall : (QuantumInformation.qubitIndexEquiv n x).1 % 2 ^ (n - 1) =
            2 ^ (n - 1) - 1 := by
          apply Nat.eq_of_testBit_eq; intro b
          by_cases hbn : b < n - 1
          · rw [Nat.testBit_mod_two_pow, decide_eq_true hbn, Bool.true_and,
              Nat.testBit_two_pow_sub_one, decide_eq_true hbn]
            have hq := hx ⟨n - 2 - b, by omega⟩; rw [htb] at hq
            simpa [show n - 1 - (n - 2 - b + 1) = b by omega] using hq
          · have hp : 2 ^ (n - 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
            rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hmlt hp),
              Nat.testBit_two_pow_sub_one, decide_eq_false hbn]
        omega
      · intro hmod k; rw [htb]
        have hall : (QuantumInformation.qubitIndexEquiv n x).1 % 2 ^ (n - 1) =
            2 ^ (n - 1) - 1 := by omega
        have hbn : n - 1 - (k.1 + 1) < n - 1 := by omega
        have h1 := Nat.testBit_mod_two_pow (QuantumInformation.qubitIndexEquiv n x).1
          (n - 1) (n - 1 - (k.1 + 1))
        rw [decide_eq_true hbn, Bool.true_and, hall, Nat.testBit_two_pow_sub_one,
          decide_eq_true hbn] at h1
        exact h1.symm
    refine actsCtrlOnMinusAnc_of_ancFlip P (fun a x g ↦ ?_) (idKronCkz n) ?_
    · rw [hu, QuantumInformation.multiControlledX_ket, QuantumInformation.ctrlFlipEquiv_apply]
      have hcond : QuantumInformation.ctrlCond (ctrlCkzSet n) ∅ (vqlsBits a x g) = (a && P x) := by
        rw [Bool.eq_iff_iff, QuantumInformation.ctrlCond_eq_true, Bool.and_eq_true, ← hP_iff x]
        simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, ctrlCkzSet,
          Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, forall_eq_or_imp,
          forall_exists_index, vqlsBits_zero]
        refine and_congr_right fun _ ↦ ⟨fun h k ↦ ?_, fun h a' k ha' ↦ ?_⟩
        · simpa [vqlsBits_def, show k.1 + 2 ≤ n by omega] using h ⟨k.1 + 2, by omega⟩ k rfl
        · subst ha'; simpa [vqlsBits_def, show k.1 + 2 ≤ n by omega] using h k
      rw [hcond]; cases a && P x <;> simp [bitFlip_last_vqlsBits]
    · intro x y; rw [idKronCkz_apply hn]
      by_cases hyx : y = x
      · subst y; dsimp only [P]
        by_cases hmod : (QuantumInformation.qubitIndexEquiv n x).1 % 2 ^ (n - 1) + 1 =
            2 ^ (n - 1) <;> simp [hmod]
      · rw [ite_eq_right ((QuantumInformation.qubitIndexEquiv n).injective.ne hyx),
          ite_eq_right hyx]
  · have hn1 : n = 1 := by omega
    subst hn1
    have hmat : idKronCkz 1 = (-1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) := by
      ext i j; rw [idKronCkz_apply (by omega), Matrix.neg_apply, Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij, Nat.mod_one]
    rw [ctrlIdKronCkzBody, ite_eq_right (by omega), hmat]
    exact ctrlNegPhase_acts 1

/-- $Z$-free, $H$-free controlled circuit realizing `dirUnitary n 4 = -cMinusMat n`. -/
noncomputable def ctrlDirFourBody (n : ℕ) : List (QuantumInformation.ElementaryGate (n + 2)) :=
  let cB := ctrlSysLift n (bCircuit n)
  let cFX := ctrlSysLift n (firstXCircuit n)
  cFX ++ cB ++ ctrlIdKronCkzBody n ++ cFX ++ cB ++ cFX

/-- $Z$-free, $H$-free controlled circuit realizing `+cMinusMat n` via `(-1) * (-cMinusMat n)`. -/
noncomputable def ctrlCnMinusBody (n : ℕ) : List (QuantumInformation.ElementaryGate (n + 2)) :=
  ctrlDirFourBody n ++ [.cx 0 (Fin.last (n + 1)) (Fin.ne_of_val_ne (by simp))]

/-- Single-Toffoli phase-kickback gate realizing controlled-`lastZ n` on the $|-\rangle$ ancilla.
-/
noncomputable def ctrlLastZGate (n : ℕ) : List (QuantumInformation.ElementaryGate (n + 2)) :=
  if h : 1 ≤ n then
    [.toffoli 0 (sysEmbed n ⟨n - 1, by omega⟩) (Fin.last (n + 1))
      (Fin.ne_of_val_ne (by simp))
      (Fin.ne_of_val_ne (by change ((n - 1 : ℕ) + 1 : ℕ) ≠ n + 1; omega))]
  else []

private lemma ctrlDirFourBody_counts (n : ℕ) :
    QuantumInformation.elemCountH (ctrlDirFourBody n) = 0 ∧
      QuantumInformation.elemCountZ (ctrlDirFourBody n) = 0 ∧
      QuantumInformation.elemCountX (ctrlDirFourBody n) = 0 ∧
      (ctrlDirFourBody n).length ≤ 16 * n + 46 := by
  have hfx_len : (firstXCircuit n).length ≤ 1 := by rw [firstXCircuit_def]; split_ifs <;> simp
  have hb_len : (bCircuit n).length ≤ n := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := bCircuit_counts n
    have hs := QuantumInformation.elemCount_sum_eq_length (bCircuit n); omega
  have hfx : QuantumInformation.elemCountH (ctrlSysLift n (firstXCircuit n)) = 0 ∧
      QuantumInformation.elemCountZ (ctrlSysLift n (firstXCircuit n)) = 0 ∧
      QuantumInformation.elemCountX (ctrlSysLift n (firstXCircuit n)) = 0 ∧
      (ctrlSysLift n (firstXCircuit n)).length ≤ 4 := by
    obtain ⟨a, b, c, d⟩ := ctrlSysLift_counts n (firstXCircuit n); exact ⟨a, b, c, by omega⟩
  have hb : QuantumInformation.elemCountH (ctrlSysLift n (bCircuit n)) = 0 ∧
      QuantumInformation.elemCountZ (ctrlSysLift n (bCircuit n)) = 0 ∧
      QuantumInformation.elemCountX (ctrlSysLift n (bCircuit n)) = 0 ∧
      (ctrlSysLift n (bCircuit n)).length ≤ 4 * n := by
    obtain ⟨a, b, c, d⟩ := ctrlSysLift_counts n (bCircuit n); exact ⟨a, b, c, by omega⟩
  have h := elemCounts_append (elemCounts_append (elemCounts_append (elemCounts_append
    (elemCounts_append hfx hb) (ctrlIdKronCkzBody_counts n)) hfx) hb) hfx
  rw [ctrlDirFourBody]; exact ⟨h.1, h.2.1, h.2.2.1, by omega⟩

private lemma ctrlCnMinusBody_counts (n : ℕ) :
    QuantumInformation.elemCountH (ctrlCnMinusBody n) = 0 ∧
      QuantumInformation.elemCountZ (ctrlCnMinusBody n) = 0 ∧
      QuantumInformation.elemCountX (ctrlCnMinusBody n) = 0 ∧
      (ctrlCnMinusBody n).length ≤ 16 * n + 47 := by
  have hcx : QuantumInformation.elemCountH
        ([.cx 0 (Fin.last (n + 1)) (Fin.ne_of_val_ne (by simp))] :
          List (QuantumInformation.ElementaryGate (n + 2))) = 0 ∧
      QuantumInformation.elemCountZ
        ([.cx 0 (Fin.last (n + 1)) (Fin.ne_of_val_ne (by simp))] :
          List (QuantumInformation.ElementaryGate (n + 2))) = 0 ∧
      QuantumInformation.elemCountX
        ([.cx 0 (Fin.last (n + 1)) (Fin.ne_of_val_ne (by simp))] :
          List (QuantumInformation.ElementaryGate (n + 2))) = 0 ∧
      ([.cx 0 (Fin.last (n + 1)) (Fin.ne_of_val_ne (by simp))] :
          List (QuantumInformation.ElementaryGate (n + 2))).length ≤ 1 := by simp
  have h := elemCounts_append (ctrlDirFourBody_counts n) hcx
  rw [ctrlCnMinusBody]; exact ⟨h.1, h.2.1, h.2.2.1, by omega⟩

private lemma ctrlDirFourBody_acts {n : ℕ} (hn : 1 ≤ n) :
    ActsCtrlOnMinusAnc (QuantumInformation.elemCircuitUnitary (ctrlDirFourBody n))
      (firstX n * bMat n * firstX n * idKronCkz n * bMat n * firstX n) := by
  have hfx := ctrlSysLift_acts (firstXCircuit n)
    (by rw [firstXCircuit_def]; split_ifs <;> simp) (firstXCircuit_matrix n)
  have hb := ctrlSysLift_acts (bCircuit n)
    ((QuantumInformation.elemCircuitIsClassical_iff_countH_countZ _).mpr
      ⟨(bCircuit_counts n).1, (bCircuit_counts n).2.1⟩) (bCircuit_matrix n)
  rw [ctrlDirFourBody]; simp only [QuantumInformation.elemCircuitUnitary_append]
  have hact := ((((hfx.trans hb).trans (ctrlIdKronCkzBody_acts hn)).trans hfx).trans hb).trans hfx
  simpa only [Matrix.mul_assoc] using hact

private lemma ctrlCnMinusBody_acts {n : ℕ} (hn : 1 ≤ n) :
    ActsCtrlOnMinusAnc (QuantumInformation.elemCircuitUnitary (ctrlCnMinusBody n))
      (cMinusMat n) := by
  rw [ctrlCnMinusBody, QuantumInformation.elemCircuitUnitary_append]
  have hact := (ctrlDirFourBody_acts hn).trans (ctrlNegPhase_acts n)
  have hmat : (-1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *
      (firstX n * bMat n * firstX n * idKronCkz n * bMat n * firstX n) = cMinusMat n := by
    rw [← neg_cMinusMat_eq hn, neg_mul, one_mul, neg_neg]
  rwa [hmat] at hact

private lemma ctrlLastZGate_acts {n : ℕ} (hn : 1 ≤ n) :
    ActsCtrlOnMinusAnc (QuantumInformation.elemCircuitUnitary (ctrlLastZGate n)) (lastZ n) := by
  rw [ctrlLastZGate, dite_eq_left hn, lastZ_eq_pauliZSite hn]
  exact ctrlZSiteToffoli_acts ⟨n - 1, by omega⟩

/-- $Z$-free, $H$-free inner controlled circuit on `(n + 2)` qubits (inside the $|-\rangle$
work-ancilla bracket) for term `l` of `oneDimLcuUnitary n α l`. -/
noncomputable def vqlsLcuCtrlBody (n : ℕ) :
    (α : Fin 3) → Fin (highDimNumTerms α) → List (QuantumInformation.ElementaryGate (n + 2))
  | 0, l => match (⟨l.1, by simpa using l.isLt⟩ : Fin 5) with
    | 0 => []
    | 1 => ctrlIncCircuit n
    | 2 => ctrlDecCircuit n
    | 3 => ctrlSysLift n (pauliXCircuit n)
    | 4 => ctrlDirFourBody n
  | 1, l => match (⟨l.1, by simpa using l.isLt⟩ : Fin 3) with
    | 0 => []
    | 1 => ctrlIncCircuit n
    | 2 => ctrlDecCircuit n
  | 2, l => match (⟨l.1, by simpa using l.isLt⟩ : Fin 10) with
    | 0 => []
    | 1 => ctrlSysLift n (lastXCircuit n)
    | 2 => ctrlSysLift n (pauliXCircuit n)
    | 3 => ctrlLastZGate n
    | 4 => ctrlIncCircuit n
    | 5 => ctrlDecCircuit n
    | 6 => ctrlCnMinusBody n
    | 7 => ctrlCnMinusBody n ++ ctrlSysLift n (pauliXCircuit n)
    | 8 => ctrlLastZGate n ++ ctrlCnMinusBody n ++ ctrlSysLift n (pauliXCircuit n)
    | 9 => ctrlSysLift n (lastXCircuit n) ++ ctrlCnMinusBody n ++
        ctrlSysLift n (pauliXCircuit n)

theorem vqlsLcuCtrlBody_counts (n : ℕ) (α : Fin 3) (l : Fin (highDimNumTerms α)) :
    QuantumInformation.elemCountH (vqlsLcuCtrlBody n α l) = 0 ∧
      QuantumInformation.elemCountZ (vqlsLcuCtrlBody n α l) = 0 ∧
      QuantumInformation.elemCountX (vqlsLcuCtrlBody n α l) = 0 ∧
      (vqlsLcuCtrlBody n α l).length ≤ 1200 * n + 100 := by
  have hinc := ctrlIncCircuit_counts n
  have hdec := ctrlDecCircuit_counts n
  have hpx_len : (pauliXCircuit n).length ≤ n := by
    rw [pauliXCircuit_def]
    obtain ⟨h1, h2, h3, h4, h5⟩ := pauliXMaskCircuit_counts n (fun _ ↦ true)
    have hs := QuantumInformation.elemCount_sum_eq_length (pauliXMaskCircuit n fun _ ↦ true)
    omega
  have hlx_len : (lastXCircuit n).length ≤ 1 := by rw [lastXCircuit_def]; split_ifs <;> simp
  have hpx : QuantumInformation.elemCountH (ctrlSysLift n (pauliXCircuit n)) = 0 ∧
      QuantumInformation.elemCountZ (ctrlSysLift n (pauliXCircuit n)) = 0 ∧
      QuantumInformation.elemCountX (ctrlSysLift n (pauliXCircuit n)) = 0 ∧
      (ctrlSysLift n (pauliXCircuit n)).length ≤ 4 * n := by
    obtain ⟨a, b, c, d⟩ := ctrlSysLift_counts n (pauliXCircuit n); exact ⟨a, b, c, by omega⟩
  have hlx : QuantumInformation.elemCountH (ctrlSysLift n (lastXCircuit n)) = 0 ∧
      QuantumInformation.elemCountZ (ctrlSysLift n (lastXCircuit n)) = 0 ∧
      QuantumInformation.elemCountX (ctrlSysLift n (lastXCircuit n)) = 0 ∧
      (ctrlSysLift n (lastXCircuit n)).length ≤ 4 := by
    obtain ⟨a, b, c, d⟩ := ctrlSysLift_counts n (lastXCircuit n); exact ⟨a, b, c, by omega⟩
  have hlz : QuantumInformation.elemCountH (ctrlLastZGate n) = 0 ∧
      QuantumInformation.elemCountZ (ctrlLastZGate n) = 0 ∧
      QuantumInformation.elemCountX (ctrlLastZGate n) = 0 ∧
      (ctrlLastZGate n).length ≤ 1 := by rw [ctrlLastZGate]; split_ifs <;> simp
  have hd4 := ctrlDirFourBody_counts n
  have hcm := ctrlCnMinusBody_counts n
  match α, l with
  | 0, l =>
    dsimp only [vqlsLcuCtrlBody]
    match (⟨l.1, by simpa using l.isLt⟩ : Fin 5) with
    | 0 => simp
    | 1 => dsimp only; exact ⟨hinc.1, hinc.2.1, hinc.2.2.1, by omega⟩
    | 2 => dsimp only; exact ⟨hdec.1, hdec.2.1, hdec.2.2.1, by omega⟩
    | 3 => dsimp only; exact ⟨hpx.1, hpx.2.1, hpx.2.2.1, by omega⟩
    | 4 => dsimp only; exact ⟨hd4.1, hd4.2.1, hd4.2.2.1, by omega⟩
  | 1, l =>
    dsimp only [vqlsLcuCtrlBody]
    match (⟨l.1, by simpa using l.isLt⟩ : Fin 3) with
    | 0 => simp
    | 1 => dsimp only; exact ⟨hinc.1, hinc.2.1, hinc.2.2.1, by omega⟩
    | 2 => dsimp only; exact ⟨hdec.1, hdec.2.1, hdec.2.2.1, by omega⟩
  | 2, l =>
    dsimp only [vqlsLcuCtrlBody]
    match (⟨l.1, by simpa using l.isLt⟩ : Fin 10) with
    | 0 => simp
    | 1 => dsimp only; exact ⟨hlx.1, hlx.2.1, hlx.2.2.1, by omega⟩
    | 2 => dsimp only; exact ⟨hpx.1, hpx.2.1, hpx.2.2.1, by omega⟩
    | 3 => dsimp only; exact ⟨hlz.1, hlz.2.1, hlz.2.2.1, by omega⟩
    | 4 => dsimp only; exact ⟨hinc.1, hinc.2.1, hinc.2.2.1, by omega⟩
    | 5 => dsimp only; exact ⟨hdec.1, hdec.2.1, hdec.2.2.1, by omega⟩
    | 6 => dsimp only; exact ⟨hcm.1, hcm.2.1, hcm.2.2.1, by omega⟩
    | 7 => dsimp only; have h := elemCounts_append hcm hpx; exact ⟨h.1, h.2.1, h.2.2.1, by omega⟩
    | 8 =>
      dsimp only; have h := elemCounts_append (elemCounts_append hlz hcm) hpx
      exact ⟨h.1, h.2.1, h.2.2.1, by omega⟩
    | 9 =>
      dsimp only; have h := elemCounts_append (elemCounts_append hlx hcm) hpx
      exact ⟨h.1, h.2.1, h.2.2.1, by omega⟩

/-- Full semantic correctness of every controlled LCU circuit on the $|-\rangle$-ancilla subspace.
-/
theorem vqlsLcuCtrlBody_acts {n : ℕ} (hn : 1 ≤ n) (α : Fin 3) (l : Fin (highDimNumTerms α)) :
    ActsCtrlOnMinusAnc (QuantumInformation.elemCircuitUnitary (vqlsLcuCtrlBody n α l))
      (oneDimLcuUnitary n α l) := by
  have hpx : ActsCtrlOnMinusAnc
      (QuantumInformation.elemCircuitUnitary (ctrlSysLift n (pauliXCircuit n))) (pauliX n) :=
    ctrlSysLift_acts (pauliXCircuit n)
      (by rw [pauliXCircuit_def]; exact pauliXMaskCircuit_isClassical n _) (pauliXCircuit_matrix n)
  have hlx : ActsCtrlOnMinusAnc
      (QuantumInformation.elemCircuitUnitary (ctrlSysLift n (lastXCircuit n))) (lastX n) :=
    ctrlSysLift_acts (lastXCircuit n)
      (by rw [lastXCircuit_def]; split_ifs <;> simp) (lastXCircuit_matrix n)
  have hnil : ActsCtrlOnMinusAnc
      (QuantumInformation.elemCircuitUnitary
        ([] : List (QuantumInformation.ElementaryGate (n + 2)))) (pauliI n) := by
    rw [QuantumInformation.elemCircuitUnitary_nil, pauliI_def]
    exact ActsCtrlOnMinusAnc.refl n
  match α, l with
  | 0, l =>
    dsimp only [vqlsLcuCtrlBody, oneDimLcuUnitary]; rw [dirUnitary_def]
    match (⟨l.1, by simpa using l.isLt⟩ : Fin 5) with
    | 0 => dsimp only; exact hnil
    | 1 => dsimp only; exact ctrlIncCircuit_acts n
    | 2 => dsimp only; exact ctrlDecCircuit_acts n
    | 3 => dsimp only; exact hpx
    | 4 => dsimp only; exact ctrlDirFourBody_acts hn
  | 1, l =>
    dsimp only [vqlsLcuCtrlBody, oneDimLcuUnitary]; rw [perUnitary_def]
    match (⟨l.1, by simpa using l.isLt⟩ : Fin 3) with
    | 0 => dsimp only; exact hnil
    | 1 => dsimp only; exact ctrlIncCircuit_acts n
    | 2 => dsimp only; exact ctrlDecCircuit_acts n
  | 2, l =>
    dsimp only [vqlsLcuCtrlBody, oneDimLcuUnitary]; rw [nrUnitary_def]
    match (⟨l.1, by simpa using l.isLt⟩ : Fin 10) with
    | 0 => dsimp only; exact hnil
    | 1 => dsimp only; exact hlx
    | 2 => dsimp only; exact hpx
    | 3 => dsimp only; exact ctrlLastZGate_acts hn
    | 4 => dsimp only; exact ctrlIncCircuit_acts n
    | 5 => dsimp only; exact ctrlDecCircuit_acts n
    | 6 => dsimp only; exact ctrlCnMinusBody_acts hn
    | 7 =>
      dsimp only; rw [QuantumInformation.elemCircuitUnitary_append]
      exact (ctrlCnMinusBody_acts hn).trans hpx
    | 8 =>
      dsimp only; rw [QuantumInformation.elemCircuitUnitary_append,
        QuantumInformation.elemCircuitUnitary_append]
      simpa only [Matrix.mul_assoc] using
        ((ctrlLastZGate_acts hn).trans (ctrlCnMinusBody_acts hn)).trans hpx
    | 9 =>
      dsimp only; rw [QuantumInformation.elemCircuitUnitary_append,
        QuantumInformation.elemCircuitUnitary_append]
      simpa only [Matrix.mul_assoc] using (hlx.trans (ctrlCnMinusBody_acts hn)).trans hpx

/-! ### 4. Reality of Elementary Quantum Circuit Matrices -/

private lemma elemGateUnitary_matrix_real {n : ℕ} (g : QuantumInformation.ElementaryGate n)
    (a b : Fin (2 ^ n)) :
    (QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemGateUnitary g).toLinearMap a b).im = 0 := by
  rw [QuantumInformation.qubitOpToMatrix_apply]
  set x := (QuantumInformation.qubitIndexEquiv n).symm b
  set y := (QuantumInformation.qubitIndexEquiv n).symm a
  by_cases hcl : QuantumInformation.elemGateIsClassical g
  · change ((QuantumInformation.elemGateUnitary g (QuantumInformation.ket x)).ofLp y).im = 0
    rw [QuantumInformation.elemGateUnitary_ket_of_isClassical hcl, QuantumInformation.ket_apply]
    split_ifs <;> simp
  · cases g with
    | h t =>
      rw [QuantumInformation.elemGateUnitary_h]
      change (((QuantumInformation.hadamardOp t) (QuantumInformation.ket x)).ofLp y).im = 0
      rw [QuantumInformation.hadamardOp_ket]
      have hcoeff : ((1 : ℂ) / (Real.sqrt 2 : ℂ)).im = 0 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_im]
      have hket_im : ∀ z : Fin n → Bool, ((QuantumInformation.ket z).ofLp y).im = 0 := fun z ↦ by
        rw [QuantumInformation.ket_apply]; split_ifs <;> simp
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Complex.mul_im, Complex.add_im,
        hcoeff, zero_mul, hket_im, Complex.ofReal_im, mul_zero, add_zero]
    | z t =>
      rw [QuantumInformation.elemGateUnitary_z]
      change (((QuantumInformation.pauliZLinearIsometryEquiv t)
        (QuantumInformation.ket x)).ofLp y).im = 0
      rw [QuantumInformation.pauliZLinearIsometryEquiv_ket, PiLp.smul_apply, smul_eq_mul,
        QuantumInformation.ket_apply]
      split_ifs <;> simp
    | x _ | cx _ _ _ | toffoli _ _ _ _ _ => exact absurd (by simp) hcl

/-- Every elementary `{H, Z, X, CX, Toffoli}` circuit has a real computational-basis matrix. -/
theorem elemCircuitUnitary_matrix_real {n : ℕ}
    (gs : List (QuantumInformation.ElementaryGate n)) (a b : Fin (2 ^ n)) :
    (QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemCircuitUnitary gs).toLinearMap a b).im = 0 := by
  induction gs generalizing a b with
  | nil => rw [qubitOpToMatrix_elemCircuit_nil, Matrix.one_apply]; split_ifs <;> simp
  | cons g gs ih =>
    have hcomp : (QuantumInformation.elemCircuitUnitary (g :: gs)).toLinearMap =
        (QuantumInformation.elemCircuitUnitary gs).toLinearMap ∘ₗ
          (QuantumInformation.elemGateUnitary g).toLinearMap := by
      ext ψ w; simp [QuantumInformation.elemCircuitUnitary_cons]
    rw [hcomp, QuantumInformation.qubitOpToMatrix_comp]
    exact matrix_mul_im_zero ih (elemGateUnitary_matrix_real g) a b

end Papers.arxiv_2601_06370
