module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Abedi, Ahmed Badawy, Amr Mohamed,
   "Communication Security via Temporal Dependency", arXiv:2607.24578,
   https://arxiv.org/abs/2607.24578. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.24578/README.md.
-/

public import Papers.arxiv_2607_24578.SecretSharing

/-!
# Row-Space Synchronization, Non-Identifiability, and Multi-Block State Chaining

Formalizes Section III-C (`Asynchronization Incidence and Propagation`,
`\label{eq:async_condition}`) of Mohsen Abedi, Ahmed Badawy, and Amr Mohamed, *Communication
Security via Temporal Dependency* (`arXiv:2607.24578v1`) over $\mathbb{F}_2 = \mathrm{ZMod}\, 2$
under standard Lean axioms:

* Row-space sufficiency (`s ∈ LinearMap.range E.vecMulLinear`) for isolating `∑ k, d k` and
  recovering `sNext` via `eveRowSpaceNextState`.
* Exact row-space duality (`s ∉ row(E) ↔ ∃ v, E *ᵥ v = 0 ∧ s ⬝ᵥ v = 1`) and statistical
  independence of Eve's coded observation `E * P` from `sNext` whenever `s ∉ row(E)`.
* Multi-block state-chained induction for Bob (`bobChainedState`, `bobRecoverData_eq`), Eve's
  post-resynchronization propagation (`eveChainedState`, `eveResyncNextState_eq`,
  `eveResync_propagates`), and joint concrete benchmark verification at `N = 4, D = 2, n = 6`.

## Main declarations

* `vecMul_mul_insertDummy_of_vecMul_eq`, `recover_sNext_of_vecMul_eq`, `eveRowSpaceNextState`,
  `eveRowSpaceNextState_eq_of_mem_range`.
* `exists_mulVec_eq_zero_and_dotProduct_eq_one`,
  `mem_range_vecMulLinear_iff_forall_mulVec_eq_zero`, `map_mul_insertedBlockPMF_eq`,
  `bind_insertedBlockPMF_joint_eq_prod`.
* `chainedBlock`, `bobChainedState`, `bobChainedState_eq`, `bobRecoverData_eq`, `eveChainedState`,
  `eveResyncNextState_eq`, `eveResync_propagates`, `benchmarkState0`, `benchmarkState1`,
  `benchmarkEveSync`, `benchmarkEveAsync`, `benchmark_n4_d2_n6`.

## Source correspondence

* Section III-C (`\label{eq:async_condition}`): `vecMul_mul_insertDummy_of_vecMul_eq`,
  `recover_sNext_of_vecMul_eq`, `eveRowSpaceNextState`, `eveRowSpaceNextState_eq_of_mem_range`,
  `exists_mulVec_eq_zero_and_dotProduct_eq_one`,
  `mem_range_vecMulLinear_iff_forall_mulVec_eq_zero`, `map_mul_insertedBlockPMF_eq`,
  `bind_insertedBlockPMF_joint_eq_prod`, `chainedBlock`, `bobChainedState`, `bobChainedState_eq`,
  `bobRecoverData_eq`, `eveChainedState`, `eveResyncNextState_eq`, `eveResync_propagates`,
  `benchmark_n4_d2_n6`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_24578

open scoped BigOperators ENNReal
open Finset Function InformationTheory Matrix

section Helpers

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact False.elim (hx rfl)
  · rfl

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

private lemma zmod_two_vec_add_self {ι : Type*} (v : ι → ZMod 2) : v + v = 0 :=
  funext fun i ↦ zmod_two_add_self (v i)

private lemma map_uniformFintype_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  ext b; rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a ha
    have hne : b ≠ e a := fun h ↦ ha (by rw [h, e.symm_apply_apply])
    simp [hne]

end Helpers

section RowSpaceAndPropagation

/-- **Row-space sufficiency (dummy-sum isolation)**: if `u ᵥ* E = s`, then `u ᵥ* Q` on
`Q = E * insertDummy x d s hs` isolates `∑ k : Fin D, d k`. -/
theorem vecMul_mul_insertDummy_of_vecMul_eq {m N D n : ℕ}
    {E : Matrix (Fin m) (Fin N) (ZMod 2)} {u : Fin m → ZMod 2}
    {s : Fin N → ZMod 2} (hu : u ᵥ* E = s) (hs : hammingNorm s = D)
    (x : Matrix (Fin (N - D)) (Fin n) (ZMod 2)) (d : Matrix (Fin D) (Fin n) (ZMod 2)) :
    u ᵥ* (E * insertDummy x d s hs) = ∑ k : Fin D, d k := by
  rw [← Matrix.vecMul_vecMul, hu, vecMul_insertDummy]

/-- **Row-space sufficiency (next-state recovery)**: when `0 < D`, `Function.LeftInverse LInv L`,
and `u ᵥ* E = s`, `LInv (u ᵥ* (E * insertDummy x (mkDummyShares L sNext r) s hs)) = sNext`. -/
theorem recover_sNext_of_vecMul_eq {m N D n : ℕ}
    {L : (Fin N → ZMod 2) → (Fin n → ZMod 2)} {LInv : (Fin n → ZMod 2) → (Fin N → ZMod 2)}
    (hD : 0 < D) (hL : Function.LeftInverse LInv L)
    {E : Matrix (Fin m) (Fin N) (ZMod 2)} {u : Fin m → ZMod 2}
    {s : Fin N → ZMod 2} (hu : u ᵥ* E = s) (hs : hammingNorm s = D)
    (x : Matrix (Fin (N - D)) (Fin n) (ZMod 2))
    (sNext : Fin N → ZMod 2) (r : Fin (D - 1) → Fin n → ZMod 2) :
    LInv (u ᵥ* (E * insertDummy x (mkDummyShares L sNext r) s hs)) = sNext := by
  rw [vecMul_mul_insertDummy_of_vecMul_eq hu hs, sum_mkDummyShares L hD sNext r, hL sNext]

/-- Eve's row-space state recovery operator when `s ∈ LinearMap.range E.vecMulLinear` (`0` else). -/
noncomputable def eveRowSpaceNextState {m N n : ℕ} (LInv : (Fin n → ZMod 2) → (Fin N → ZMod 2))
    (E : Matrix (Fin m) (Fin N) (ZMod 2)) (Q : Matrix (Fin m) (Fin n) (ZMod 2))
    (s : Fin N → ZMod 2) : Fin N → ZMod 2 := by
  classical exact if h : s ∈ LinearMap.range E.vecMulLinear then LInv (h.choose ᵥ* Q) else 0
/-- Definitional expansion of `eveRowSpaceNextState`. -/
theorem eveRowSpaceNextState_def {m N n : ℕ} (LInv : (Fin n → ZMod 2) → (Fin N → ZMod 2))
    (E : Matrix (Fin m) (Fin N) (ZMod 2)) (Q : Matrix (Fin m) (Fin n) (ZMod 2))
    (s : Fin N → ZMod 2) :
    eveRowSpaceNextState LInv E Q s = by
      classical
      exact if h : s ∈ LinearMap.range E.vecMulLinear then LInv (h.choose ᵥ* Q) else 0 := by rfl

@[simp] theorem eveRowSpaceNextState_eq_of_mem_range {m N D n : ℕ}
    {L : (Fin N → ZMod 2) → (Fin n → ZMod 2)} {LInv : (Fin n → ZMod 2) → (Fin N → ZMod 2)}
    (hD : 0 < D) (hL : Function.LeftInverse LInv L)
    {E : Matrix (Fin m) (Fin N) (ZMod 2)} {s : Fin N → ZMod 2}
    (hs_row : s ∈ LinearMap.range E.vecMulLinear) (hs : hammingNorm s = D)
    (x : Matrix (Fin (N - D)) (Fin n) (ZMod 2))
    (sNext : Fin N → ZMod 2) (r : Fin (D - 1) → Fin n → ZMod 2) :
    eveRowSpaceNextState LInv E (E * insertDummy x (mkDummyShares L sNext r) s hs) s = sNext := by
  classical
  rw [eveRowSpaceNextState_def, dite_eq_left_of_eq_true (eq_true hs_row)]
  exact recover_sNext_of_vecMul_eq hD hL hs_row.choose_spec hs x sNext r

/-- **Dual kernel witness (`s ∉ row(E)`)**: if `s ∉ LinearMap.range E.vecMulLinear`, there exists
`v : Fin N → ZMod 2` satisfying `E *ᵥ v = 0` and `s ⬝ᵥ v = 1`. -/
theorem exists_mulVec_eq_zero_and_dotProduct_eq_one {m N : ℕ}
    {E : Matrix (Fin m) (Fin N) (ZMod 2)} {s : Fin N → ZMod 2}
    (hs : s ∉ LinearMap.range E.vecMulLinear) :
    ∃ v : Fin N → ZMod 2, E *ᵥ v = 0 ∧ s ⬝ᵥ v = 1 := by
  obtain ⟨f, hfs, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hs inferInstance
  let v : Fin N → ZMod 2 := fun i ↦ f (Pi.single i 1)
  have hdot : ∀ w : Fin N → ZMod 2, w ⬝ᵥ v = f w := fun w ↦ by
    have hw : w = ∑ i : Fin N, w i • Pi.single i 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    simp [dotProduct, v, map_sum, map_smul]
  refine ⟨v, ?_, by rw [hdot s]; exact zmod_two_eq_one_of_ne_zero hfs⟩
  ext t
  have hEt_mem : E t ∈ LinearMap.range E.vecMulLinear :=
    ⟨Pi.single t 1, by ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]⟩
  have hfEt : f (E t) = 0 := by
    have hm := Submodule.mem_map_of_mem (f := f) hEt_mem
    rwa [hfW, Submodule.mem_bot] at hm
  simpa [Matrix.mulVec, hdot (E t)] using hfEt

/-- Exact row-space duality over $\mathbb{F}_2$: `s ∈ row(E) ↔ ∀ v, E *ᵥ v = 0 → s ⬝ᵥ v = 0`. -/
theorem mem_range_vecMulLinear_iff_forall_mulVec_eq_zero {m N : ℕ}
    (E : Matrix (Fin m) (Fin N) (ZMod 2)) (s : Fin N → ZMod 2) :
    s ∈ LinearMap.range E.vecMulLinear ↔ ∀ v : Fin N → ZMod 2, E *ᵥ v = 0 → s ⬝ᵥ v = 0 := by
  refine ⟨fun ⟨u, hu⟩ v hv ↦ ?_, fun h ↦ ?_⟩
  · rw [← hu]; change (u ᵥ* E) ⬝ᵥ v = 0; rw [← Matrix.dotProduct_mulVec, hv, dotProduct_zero]
  · by_contra hs
    obtain ⟨v, hv0, hsv⟩ := exists_mulVec_eq_zero_and_dotProduct_eq_one hs
    exact one_ne_zero (hsv ▸ h v hv0)

/-- **Information-theoretic non-identifiability under asynchronization (`s ∉ row(E)`)**: when
`s ∉ LinearMap.range E.vecMulLinear`, the distribution of `E * P` under
`P ~ insertedBlockPMF L s hs sNext` is identical for all `sNext₁` and `sNext₂`. -/
theorem map_mul_insertedBlockPMF_eq {m N D n : ℕ}
    (L : (Fin N → ZMod 2) → (Fin n → ZMod 2)) {E : Matrix (Fin m) (Fin N) (ZMod 2)}
    {s : Fin N → ZMod 2} (hs : hammingNorm s = D)
    (hs_row : s ∉ LinearMap.range E.vecMulLinear) (sNext₁ sNext₂ : Fin N → ZMod 2) :
    (insertedBlockPMF L s hs sNext₁).map (fun P ↦ E * P) =
      (insertedBlockPMF L s hs sNext₂).map (fun P ↦ E * P) := by
  have hD : 0 < D := hs ▸ hammingNorm_pos_iff.mpr fun h0 ↦ hs_row (h0 ▸ Submodule.zero_mem _)
  obtain ⟨v, hvE, hvs⟩ := exists_mulVec_eq_zero_and_dotProduct_eq_one hs_row
  let δ : Fin n → ZMod 2 := L sNext₁ + L sNext₂
  let Δ : Matrix (Fin N) (Fin n) (ZMod 2) := Matrix.vecMulVec v δ
  have hEΔ : E * Δ = 0 := by
    ext t c
    have hsum : (∑ i : Fin N, E t i * (v i * δ c)) = (∑ i : Fin N, E t i * v i) * δ c := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
    have hEt : (∑ i : Fin N, E t i * v i) = 0 := congrFun hvE t
    simp [Δ, Matrix.mul_apply, Matrix.vecMulVec_apply, hsum, hEt]
  have hsΔ : s ᵥ* Δ = δ := by
    ext c
    have hvs' : (∑ i : Fin N, s i * v i) = 1 := hvs
    have hsum : (∑ i : Fin N, s i * (v i * δ c)) = (∑ i : Fin N, s i * v i) * δ c := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
    simp [Δ, Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, hsum, hvs']
  have hΔΔ : Δ + Δ = 0 := by ext i c; exact zmod_two_add_self (Δ i c)
  have hinv : ∀ P : Matrix (Fin N) (Fin n) (ZMod 2), P + Δ + Δ = P := fun P ↦ by
    rw [add_assoc, hΔΔ, add_zero]
  let eSub : {P : Matrix (Fin N) (Fin n) (ZMod 2) // s ᵥ* P = L sNext₁} ≃
      {P : Matrix (Fin N) (Fin n) (ZMod 2) // s ᵥ* P = L sNext₂} :=
    { toFun := fun P ↦ ⟨P.1 + Δ, by
        rw [Matrix.vecMul_add, P.2, hsΔ]; dsimp [δ]
        rw [← add_assoc, zmod_two_vec_add_self, zero_add]⟩
      invFun := fun P ↦ ⟨P.1 + Δ, by
        rw [Matrix.vecMul_add, P.2, hsΔ]; dsimp [δ]
        rw [add_comm (L sNext₁) (L sNext₂), ← add_assoc, zmod_two_vec_add_self, zero_add]⟩
      left_inv := fun P ↦ Subtype.ext (hinv P.1)
      right_inv := fun P ↦ Subtype.ext (hinv P.1) }
  let eParam := ((insertedBlockParamEquiv L s hs hD sNext₁).trans eSub).trans
    (insertedBlockParamEquiv L s hs hD sNext₂).symm
  rw [insertedBlockPMF_eq_map_prod, insertedBlockPMF_eq_map_prod]
  conv_rhs => rw [← map_uniformFintype_equiv eParam]
  rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
  congr 1; ext xr t c
  have hval : insertDummy (eParam xr).1 (mkDummyShares L sNext₂ (eParam xr).2) s hs =
      insertDummy xr.1 (mkDummyShares L sNext₁ xr.2) s hs + Δ := by
    have h := congrArg Subtype.val
      ((insertedBlockParamEquiv L s hs hD sNext₂).apply_symm_apply
        (eSub (insertedBlockParamEquiv L s hs hD sNext₁ xr)))
    rw [coe_insertedBlockParamEquiv_apply] at h
    exact h.trans (by
      change ((insertedBlockParamEquiv L s hs hD sNext₁ xr) : Matrix (Fin N) (Fin n) (ZMod 2)) +
        Δ = _
      rw [coe_insertedBlockParamEquiv_apply])
  dsimp only [Function.comp_apply]
  rw [hval, Matrix.mul_add, hEΔ, add_zero]

/-- **Joint product factorization under asynchronization**: for any prior `π` on `sNext`, when
`s ∉ LinearMap.range E.vecMulLinear`, `(sNext, E * P)` is distributed as an independent product. -/
theorem bind_insertedBlockPMF_joint_eq_prod {m N D n : ℕ}
    (L : (Fin N → ZMod 2) → (Fin n → ZMod 2)) {E : Matrix (Fin m) (Fin N) (ZMod 2)}
    {s : Fin N → ZMod 2} (hs : hammingNorm s = D)
    (hs_row : s ∉ LinearMap.range E.vecMulLinear) (π : PMF (Fin N → ZMod 2)) :
    (π.bind fun sNext ↦ (insertedBlockPMF L s hs sNext).map fun P ↦ (sNext, E * P)) =
      π.prod ((insertedBlockPMF L s hs 0).map fun P ↦ E * P) := by
  classical
  ext ⟨s₁, Q⟩; rw [PMF.bind_apply, PMF.prod_apply, tsum_eq_single s₁]
  · congr 1; rw [← map_mul_insertedBlockPMF_eq L hs hs_row s₁ 0, PMF.map_apply, PMF.map_apply]
    exact tsum_congr fun P ↦ by simp
  · intro s' hs'
    have hzero : ((insertedBlockPMF L s hs s').map fun P ↦ (s', E * P)) (s₁, Q) = 0 := by
      rw [PMF.map_apply]; exact (tsum_congr fun P ↦ by simp [hs'.symm]).trans tsum_zero
    rw [hzero, mul_zero]

/-- Transmitted `N × n` packet block at index `b : ℕ` in a state-chained RLNC session. -/
def chainedBlock {N D n : ℕ} (L : (Fin N → ZMod 2) → (Fin n → ZMod 2))
    (x : ℕ → Matrix (Fin (N - D)) (Fin n) (ZMod 2))
    (r : ℕ → Fin (D - 1) → Fin n → ZMod 2)
    (s : ℕ → Fin N → ZMod 2) (hs : ∀ b : ℕ, hammingNorm (s b) = D) (b : ℕ) :
    Matrix (Fin N) (Fin n) (ZMod 2) :=
  insertDummy (x b) (mkDummyShares L (s (b + 1)) (r b)) (s b) (hs b)
/-- Definitional expansion of `chainedBlock`. -/
theorem chainedBlock_def {N D n : ℕ} (L : (Fin N → ZMod 2) → (Fin n → ZMod 2))
    (x : ℕ → Matrix (Fin (N - D)) (Fin n) (ZMod 2))
    (r : ℕ → Fin (D - 1) → Fin n → ZMod 2)
    (s : ℕ → Fin N → ZMod 2) (hs : ∀ b : ℕ, hammingNorm (s b) = D) (b : ℕ) :
    chainedBlock L x r s hs b =
      insertDummy (x b) (mkDummyShares L (s (b + 1)) (r b)) (s b) (hs b) := by rfl

/-- Bob's recursive synchronization-state decoder across blocks `b : ℕ` starting from `s₀`. -/
noncomputable def bobChainedState (D : ℕ) {N n : ℕ} {mB : ℕ → ℕ}
    (LInv : (Fin n → ZMod 2) → (Fin N → ZMod 2)) (s₀ : Fin N → ZMod 2)
    (B : ∀ b : ℕ, Matrix (Fin (mB b)) (Fin N) (ZMod 2))
    (QB : ∀ b : ℕ, Matrix (Fin (mB b)) (Fin n) (ZMod 2)) : ℕ → Fin N → ZMod 2
  | 0 => s₀
  | b + 1 =>
    let sPrev := bobChainedState D LInv s₀ B QB b
    if h : hammingNorm sPrev = D then
      combineShares LInv (extractDummy (rlncDecode (B b) (QB b)) sPrev h)
    else 0

@[simp, grind =]
theorem bobChainedState_zero (D : ℕ) {N n : ℕ} {mB : ℕ → ℕ}
    (LInv : (Fin n → ZMod 2) → (Fin N → ZMod 2)) (s₀ : Fin N → ZMod 2)
    (B : ∀ b : ℕ, Matrix (Fin (mB b)) (Fin N) (ZMod 2))
    (QB : ∀ b : ℕ, Matrix (Fin (mB b)) (Fin n) (ZMod 2)) :
    bobChainedState D LInv s₀ B QB 0 = s₀ := by rfl

@[simp, grind =]
theorem bobChainedState_succ (D : ℕ) {N n : ℕ} {mB : ℕ → ℕ}
    (LInv : (Fin n → ZMod 2) → (Fin N → ZMod 2)) (s₀ : Fin N → ZMod 2)
    (B : ∀ b : ℕ, Matrix (Fin (mB b)) (Fin N) (ZMod 2))
    (QB : ∀ b : ℕ, Matrix (Fin (mB b)) (Fin n) (ZMod 2)) (b : ℕ) :
    bobChainedState D LInv s₀ B QB (b + 1) =
      let sPrev := bobChainedState D LInv s₀ B QB b
      if h : hammingNorm sPrev = D then
        combineShares LInv (extractDummy (rlncDecode (B b) (QB b)) sPrev h)
      else 0 := by rfl

/-- **Multi-block state-chained induction for Bob (state recovery)** across all blocks `b : ℕ`. -/
theorem bobChainedState_eq {N D n : ℕ} {mB : ℕ → ℕ}
    {L : (Fin N → ZMod 2) → (Fin n → ZMod 2)} {LInv : (Fin n → ZMod 2) → (Fin N → ZMod 2)}
    (hD : 0 < D) (hL : Function.LeftInverse LInv L)
    (x : ℕ → Matrix (Fin (N - D)) (Fin n) (ZMod 2))
    (r : ℕ → Fin (D - 1) → Fin n → ZMod 2)
    (s : ℕ → Fin N → ZMod 2) (hs : ∀ b : ℕ, hammingNorm (s b) = D)
    {B : ∀ b : ℕ, Matrix (Fin (mB b)) (Fin N) (ZMod 2)}
    {QB : ∀ b : ℕ, Matrix (Fin (mB b)) (Fin n) (ZMod 2)}
    (hB : ∀ b : ℕ, (B b).rank = N)
    (hQB : ∀ b : ℕ, QB b = B b * chainedBlock L x r s hs b) :
    ∀ b : ℕ, bobChainedState D LInv (s 0) B QB b = s b
  | 0 => rfl
  | b + 1 => by
    have ih := bobChainedState_eq hD hL x r s hs hB hQB b
    rw [bobChainedState_succ]; dsimp only
    rw [ih, dite_eq_left_of_eq_true (eq_true (hs b)), hQB b, rlncDecode_mul_of_rank_eq (hB b),
      chainedBlock_def, extractDummy_insertDummy, combineShares_mkDummyShares hD hL]

/-- **Multi-block state-chained induction for Bob (data recovery)** across all blocks `b : ℕ`. -/
theorem bobRecoverData_eq {N D n : ℕ} {mB : ℕ → ℕ}
    {L : (Fin N → ZMod 2) → (Fin n → ZMod 2)} {LInv : (Fin n → ZMod 2) → (Fin N → ZMod 2)}
    (hD : 0 < D) (hL : Function.LeftInverse LInv L)
    (x : ℕ → Matrix (Fin (N - D)) (Fin n) (ZMod 2))
    (r : ℕ → Fin (D - 1) → Fin n → ZMod 2)
    (s : ℕ → Fin N → ZMod 2) (hs : ∀ b : ℕ, hammingNorm (s b) = D)
    {B : ∀ b : ℕ, Matrix (Fin (mB b)) (Fin N) (ZMod 2)}
    {QB : ∀ b : ℕ, Matrix (Fin (mB b)) (Fin n) (ZMod 2)}
    (hB : ∀ b : ℕ, (B b).rank = N)
    (hQB : ∀ b : ℕ, QB b = B b * chainedBlock L x r s hs b) (b : ℕ) :
    extractData (rlncDecode (B b) (QB b))
      (bobChainedState D LInv (s 0) B QB b)
      (by rw [bobChainedState_eq hD hL x r s hs hB hQB b]; exact hs b) = x b := by
  have hst := bobChainedState_eq hD hL x r s hs hB hQB b
  have hdec : rlncDecode (B b) (QB b) = chainedBlock L x r s hs b := by
    rw [hQB b, rlncDecode_mul_of_rank_eq (hB b)]
  have hgen : ∀ (s' : Fin N → ZMod 2) (hs' : hammingNorm s' = D),
      s' = s b → extractData (rlncDecode (B b) (QB b)) s' hs' = x b := by
    rintro _ hs' rfl; rw [hdec, chainedBlock_def, extractData_insertDummy]
  exact hgen _ _ hst

/-- Eve's recursive row-space synchronization sequence starting from `sStart` at `bStart : ℕ`. -/
noncomputable def eveChainedState {N n : ℕ} {mE : ℕ → ℕ}
    (LInv : (Fin n → ZMod 2) → (Fin N → ZMod 2)) (bStart : ℕ) (sStart : Fin N → ZMod 2)
    (E : ∀ b : ℕ, Matrix (Fin (mE b)) (Fin N) (ZMod 2))
    (QE : ∀ b : ℕ, Matrix (Fin (mE b)) (Fin n) (ZMod 2)) : ℕ → Fin N → ZMod 2
  | 0 => sStart
  | j + 1 =>
    eveRowSpaceNextState LInv (E (bStart + j)) (QE (bStart + j))
      (eveChainedState LInv bStart sStart E QE j)

@[simp, grind =]
theorem eveChainedState_zero {N n : ℕ} {mE : ℕ → ℕ}
    (LInv : (Fin n → ZMod 2) → (Fin N → ZMod 2)) (bStart : ℕ) (sStart : Fin N → ZMod 2)
    (E : ∀ b : ℕ, Matrix (Fin (mE b)) (Fin N) (ZMod 2))
    (QE : ∀ b : ℕ, Matrix (Fin (mE b)) (Fin n) (ZMod 2)) :
    eveChainedState LInv bStart sStart E QE 0 = sStart := by rfl

@[simp, grind =]
theorem eveChainedState_succ {N n : ℕ} {mE : ℕ → ℕ}
    (LInv : (Fin n → ZMod 2) → (Fin N → ZMod 2)) (bStart : ℕ) (sStart : Fin N → ZMod 2)
    (E : ∀ b : ℕ, Matrix (Fin (mE b)) (Fin N) (ZMod 2))
    (QE : ∀ b : ℕ, Matrix (Fin (mE b)) (Fin n) (ZMod 2)) (j : ℕ) :
    eveChainedState LInv bStart sStart E QE (j + 1) =
      eveRowSpaceNextState LInv (E (bStart + j)) (QE (bStart + j))
        (eveChainedState LInv bStart sStart E QE j) := by rfl

/-- **Eve's resynchronization step at block `b + i`**: full rank `(E (b + i)).rank = N` plus
identification of `s (b + i)` among `N.choose D` candidates recovers `s (b + i + 1)`. -/
theorem eveResyncNextState_eq {N D n : ℕ} {mE : ℕ → ℕ}
    {L : (Fin N → ZMod 2) → (Fin n → ZMod 2)} {LInv : (Fin n → ZMod 2) → (Fin N → ZMod 2)}
    (hD : 0 < D) (hL : Function.LeftInverse LInv L)
    (x : ℕ → Matrix (Fin (N - D)) (Fin n) (ZMod 2))
    (r : ℕ → Fin (D - 1) → Fin n → ZMod 2)
    (s : ℕ → Fin N → ZMod 2) (hs : ∀ k : ℕ, hammingNorm (s k) = D)
    {E : ∀ k : ℕ, Matrix (Fin (mE k)) (Fin N) (ZMod 2)}
    {QE : ∀ k : ℕ, Matrix (Fin (mE k)) (Fin n) (ZMod 2)}
    {b i : ℕ} (hE : (E (b + i)).rank = N)
    (hQE : QE (b + i) = E (b + i) * chainedBlock L x r s hs (b + i)) :
    combineShares LInv
      (extractDummy (rlncDecode (E (b + i)) (QE (b + i))) (s (b + i)) (hs (b + i))) =
      s (b + i + 1) := by
  rw [hQE, rlncDecode_mul_of_rank_eq hE, chainedBlock_def, extractDummy_insertDummy,
    combineShares_mkDummyShares hD hL]

/-- **Eve's post-resynchronization propagation**: once resynchronized at block `b + i`,
`eveChainedState` restores `s (b + i + 1 + j)` across all subsequent blocks `j ≤ K` where
`s (b + i + 1 + m) ∈ LinearMap.range (E (b + i + 1 + m)).vecMulLinear`. -/
theorem eveResync_propagates {N D n : ℕ} {mE : ℕ → ℕ}
    {L : (Fin N → ZMod 2) → (Fin n → ZMod 2)} {LInv : (Fin n → ZMod 2) → (Fin N → ZMod 2)}
    (hD : 0 < D) (hL : Function.LeftInverse LInv L)
    (x : ℕ → Matrix (Fin (N - D)) (Fin n) (ZMod 2))
    (r : ℕ → Fin (D - 1) → Fin n → ZMod 2)
    (s : ℕ → Fin N → ZMod 2) (hs : ∀ k : ℕ, hammingNorm (s k) = D)
    {E : ∀ k : ℕ, Matrix (Fin (mE k)) (Fin N) (ZMod 2)}
    {QE : ∀ k : ℕ, Matrix (Fin (mE k)) (Fin n) (ZMod 2)}
    {b i K : ℕ} (hE_resync : (E (b + i)).rank = N)
    (hQE : ∀ k : ℕ, QE k = E k * chainedBlock L x r s hs k)
    (hrow : ∀ m < K, s (b + i + 1 + m) ∈ LinearMap.range (E (b + i + 1 + m)).vecMulLinear) :
    ∀ j ≤ K,
      eveChainedState LInv (b + i + 1)
        (combineShares LInv
          (extractDummy (rlncDecode (E (b + i)) (QE (b + i))) (s (b + i)) (hs (b + i))))
        E QE j = s (b + i + 1 + j)
  | 0, _ => by simpa using eveResyncNextState_eq hD hL x r s hs hE_resync (hQE (b + i))
  | j + 1, hjK => by
    have ih := eveResync_propagates hD hL x r s hs hE_resync hQE hrow j (Nat.le_of_succ_le hjK)
    rw [eveChainedState_succ, ih, hQE (b + i + 1 + j), chainedBlock_def,
      eveRowSpaceNextState_eq_of_mem_range hD hL (hrow j (Nat.lt_of_succ_le hjK))
        (hs (b + i + 1 + j)), Nat.add_assoc]

end RowSpaceAndPropagation

/-! ### Concrete benchmark witnesses on `N = 4, D = 2, n = 6` -/

section Benchmark

/-- Interleaved weight-`2` synchronization state `(0, 1, 0, 1)` on `Fin 4 → ZMod 2`. -/
def benchmarkState0 : Fin 4 → ZMod 2 := ![0, 1, 0, 1]
@[simp] theorem hammingNorm_benchmarkState0 : hammingNorm benchmarkState0 = 2 := by decide

/-- Distinct weight-`2` next synchronization state `(1, 1, 0, 0)` on `Fin 4 → ZMod 2`. -/
def benchmarkState1 : Fin 4 → ZMod 2 := ![1, 1, 0, 0]
@[simp] theorem hammingNorm_benchmarkState1 : hammingNorm benchmarkState1 = 2 := by decide

/-- Rank-`3` `3 × 4` Eve matrix whose row space contains `benchmarkState0 = (0, 1, 0, 1)`. -/
def benchmarkEveSync : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  Matrix.of fun (t : Fin 3) ↦ match t with
    | 0 => ![1, 0, 0, 0] | 1 => ![0, 1, 0, 0] | 2 => ![0, 0, 0, 1]

/-- Rank-`3` `3 × 4` Eve matrix whose row space omits `benchmarkState0 = (0, 1, 0, 1)`. -/
def benchmarkEveAsync : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  Matrix.of fun (t : Fin 3) ↦ match t with
    | 0 => ![1, 0, 0, 0] | 1 => ![0, 1, 0, 0] | 2 => ![0, 0, 1, 0]

/-- Joint concrete benchmark verification at `N = 4, D = 2, n = 6`. -/
theorem benchmark_n4_d2_n6 :
    (TauCeti.weightShell (Fin 4) (ZMod 2) 2).card = 6 ∧
      benchmarkState0 ∈ TauCeti.weightShell (Fin 4) (ZMod 2) 2 ∧
      benchmarkState1 ∈ TauCeti.weightShell (Fin 4) (ZMod 2) 2 ∧
      benchmarkState0 ≠ benchmarkState1 ∧
      (∀ k : Fin 2,
        pmfEntropyBase 2
          ((secretSharePMF 2 (Pi.zeroPadLinearMap (ZMod 2) 4 6) benchmarkState1).map
            (fun d ↦ d k)) = 6) ∧
      (insertedBlockPMF (Pi.zeroPadLinearMap (ZMod 2) 4 6) benchmarkState0
          hammingNorm_benchmarkState0 benchmarkState1).map
          (fun P (j : ({0, 1, 2} : Finset (Fin 4))) ↦ P j.1) =
        PMF.uniformFintype (({0, 1, 2} : Finset (Fin 4)) → Fin 6 → ZMod 2) ∧
      benchmarkEveSync.rank < 4 ∧
      benchmarkState0 ∈ LinearMap.range benchmarkEveSync.vecMulLinear ∧
      benchmarkState0 ∉ LinearMap.range benchmarkEveAsync.vecMulLinear ∧
      (insertedBlockPMF (Pi.zeroPadLinearMap (ZMod 2) 4 6) benchmarkState0
          hammingNorm_benchmarkState0 benchmarkState1).map
          (fun P ↦ benchmarkEveAsync * P) =
        (insertedBlockPMF (Pi.zeroPadLinearMap (ZMod 2) 4 6) benchmarkState0
          hammingNorm_benchmarkState0 benchmarkState0).map
          (fun P ↦ benchmarkEveAsync * P) := by
  have hs0_not_row : benchmarkState0 ∉ LinearMap.range benchmarkEveAsync.vecMulLinear := by
    rw [mem_range_vecMulLinear_iff_forall_mulVec_eq_zero]; intro hall
    have hv0 : benchmarkEveAsync *ᵥ ![0, 0, 0, 1] = 0 := by ext t; fin_cases t <;> decide
    have hdot := hall ![0, 0, 0, 1] hv0; revert hdot; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs0_not_row, ?_⟩
  · rw [card_weightShell_zmod_two]; decide
  · rw [TauCeti.mem_weightShell]; exact hammingNorm_benchmarkState0
  · rw [TauCeti.mem_weightShell]; exact hammingNorm_benchmarkState1
  · intro h; have h0 := congrFun h 0; revert h0; decide
  · intro k
    simpa using pmfEntropyBase_map_secretSharePMF_row
      (Pi.zeroPadLinearMap (ZMod 2) 4 6) (by decide) benchmarkState1 k
  · refine map_insertedBlockPMF_of_not_subset (Pi.zeroPadLinearMap (ZMod 2) 4 6)
      hammingNorm_benchmarkState0 benchmarkState1 fun hsub ↦ ?_
    have h3 : (3 : Fin 4) ∈ Finset.univ.filter (fun j : Fin 4 ↦ benchmarkState0 j ≠ 0) := by decide
    have hmem := hsub h3; revert hmem; decide
  · exact (Matrix.rank_le_height benchmarkEveSync).trans_lt (by decide)
  · refine ⟨![0, 1, 1], ?_⟩; ext j; fin_cases j <;> decide
  · exact map_mul_insertedBlockPMF_eq (Pi.zeroPadLinearMap (ZMod 2) 4 6)
      hammingNorm_benchmarkState0 hs0_not_row benchmarkState1 benchmarkState0

end Benchmark


end Papers.arxiv_2607_24578
