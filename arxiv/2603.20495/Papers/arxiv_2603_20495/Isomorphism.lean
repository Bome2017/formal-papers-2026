module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Chapman, Ilan Levin, "Central Products
   of Cayley-Dickson Loops", arXiv:2603.20495, https://arxiv.org/abs/2603.20495v3, DOI:
   https://doi.org/10.46298/jonas.17802. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20495.Commutators
public import Papers.arxiv_2603_20495.LoopCentralProduct

/-!
# Center and Isomorphism Rigidity of Central Products

This module formalizes center identification and Theorem 3.6
(factor isomorphism rigidity for `n ≥ 3`) from Sections 2–3 of Adam Chapman and Ilan Levin,
*"Central Products of Cayley-Dickson Loops"*
(`arXiv:2603.20495v3`, *Journal of Non-Associative Structures* 1(1), 2026, `jonas18583.tex`):

1. **Center of a Cayley–Dickson loop and of a central product (`§2, L47; §3, L60`)**:
   - `CayleyDicksonLoop.center_eq_scalarSet`: for `n ≥ 2` and `char(F) ≠ 2`,
     `Loop.center (CayleyDicksonLoop F n Z hneg γ) = scalarSet`.
   - `centerSet ⊆ Loop.center (CentralProduct F m n Z hneg γ)` for all `m, n`, and for `n ≥ 2`
     and `char(F) ≠ 2`, `Loop.center A = centerSet` (`center_eq_centerSet`).
   - `centralProduct_two_mulEquiv_loopCentralProduct`: isomorphism between
     `CentralProduct F 2 n Z hneg γ` and `LoopCentralProduct` along `Loop.center D_i`.
2. **Rank preservation under loop isomorphisms (`n ≥ 3`; `§3, L149–151`)**:
   - Any loop isomorphism `φ : D_1 ∗ ⋯ ∗ D_m ≃* E_1 ∗ ⋯ ∗ E_m` preserves `centerSet`, descends to
     a bijection on `A / Z`, preserves `|C_A(y) / Z|` (without assuming `Z` is finite), and for
     `n ≥ 3` preserves `rank` because `c_k = |b_k - 1/2| = (1/2) · |2p - 1|^k` is strictly
     decreasing.
3. **Theorem 3.6 (`exists_perm_factor_mulEquiv`; `§3, L145–151`)**:
   - If `D_1, …, D_m, E_1, …, E_m` are `n`-fold Cayley–Dickson loops over `Z` with `n ≥ 3` and
     `D_1 ∗ ⋯ ∗ D_m ≃* E_1 ∗ ⋯ ∗ E_m`, then there exists `σ : Equiv.Perm (Fin m)` such that
     `D_j ≃* E_{σ(j)}` for all `j : Fin m`.
4. **Concrete witness (`§3`, Corollary 3.3, Theorem 3.6)**:
   - `nonvacuity_centralProduct_octonions`: concrete witness on `O_16 ∗ O_16`.
-/

public section

namespace Papers.arxiv_2603_20495

namespace CayleyDicksonLoop

/-- For `n ≥ 2` and `char(F) ≠ 2`, the loop center of `CayleyDicksonLoop F n Z hneg γ` is
precisely `CayleyDicksonLoop.scalarSet` (`jonas18583.tex`, §2, L47; §3, L60). -/
theorem center_eq_scalarSet {F : Type*} [Field F] {n : ℕ} {Z : Subgroup Fˣ}
    {hneg : (-1 : Fˣ) ∈ Z} {γ : Fin n → Z} (h2 : (2 : F) ≠ 0) (hn : 2 ≤ n) :
    Loop.center (CayleyDicksonLoop F n Z hneg γ) = scalarSet := by
  ext x
  constructor
  · intro hx
    by_contra hxs
    rw [mem_scalarSet_iff] at hxs
    have h2pow : 2 < 2 ^ n := by
      calc
        2 < 2 ^ 2 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    let w₁ : Fin (2 ^ n) := ⟨1, by omega⟩
    let w₂ : Fin (2 ^ n) := ⟨2, h2pow⟩
    have hw₁0 : w₁ ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      change 1 = 0 at this
      omega
    have hw₂0 : w₂ ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      change 2 = 0 at this
      omega
    have hw₁₂ : w₁ ≠ w₂ := by
      intro h
      have := congrArg Fin.val h
      change 1 = 2 at this
      omega
    obtain ⟨w, hw0, hwx⟩ : ∃ w : Fin (2 ^ n), w ≠ 0 ∧ x.idx ≠ w := by
      by_cases h1 : x.idx = w₁
      · exact ⟨w₂, hw₂0, h1 ▸ hw₁₂⟩
      · exact ⟨w₁, hw₁0, h1⟩
    let y : CayleyDicksonLoop F n Z hneg γ := ⟨1, w⟩
    have hcomm : x * y = y * x := hx.2 y
    have hanti : idxAnticomm x.idx y.idx = true :=
      idxAnticomm_eq_true_iff.mpr ⟨hxs, hw0, hwx⟩
    have hsign := loopMulCoeff_comm_sign (F := F) (hneg := hneg) γ x.idx y.idx
    simp only [hanti, ↓reduceIte] at hsign
    have hcoeff := congrArg coeff hcomm
    simp only [mul_coeff, y, mul_one, one_mul, hsign] at hcoeff
    have hneg1 : (⟨-1, hneg⟩ : Z) = 1 := by
      have h' : x.coeff * (⟨-1, hneg⟩ : Z) * loopMulCoeff hneg γ w.val x.idx.val =
          x.coeff * 1 * loopMulCoeff hneg γ w.val x.idx.val := by
        calc
          x.coeff * (⟨-1, hneg⟩ : Z) * loopMulCoeff hneg γ w.val x.idx.val
            = x.coeff * (⟨-1, hneg⟩ * loopMulCoeff hneg γ w.val x.idx.val) := by ac_rfl
          _ = x.coeff * loopMulCoeff hneg γ w.val x.idx.val := hcoeff
          _ = x.coeff * 1 * loopMulCoeff hneg γ w.val x.idx.val := by rw [mul_one]
      exact mul_left_cancel (mul_right_cancel h')
    have hF : (-1 : F) = 1 := by
      have := congrArg (fun z : Z ↦ ((z : Fˣ) : F)) hneg1
      simpa using this
    apply h2
    have hsum : (-1 : F) + 1 = 1 + 1 := congrArg (fun a : F ↦ a + 1) hF
    rw [neg_add_cancel, one_add_one_eq_two] at hsum
    exact hsum.symm
  · intro hx
    exact scalarSet_subset_center hx

end CayleyDicksonLoop

namespace CentralProduct

variable {F : Type*} [Field F] {m n : ℕ} {Z : Subgroup Fˣ} {hneg : (-1 : Fˣ) ∈ Z}

/-! ### 1. Centrality and center identification -/

/-- Every element of `centerSet` commutes with every element of `CentralProduct`. -/
theorem mul_comm_of_mem_centerSet {γ : Fin m → Fin n → Z}
    {c : CentralProduct F m n Z hneg γ} (hc : c ∈ centerSet)
    (y : CentralProduct F m n Z hneg γ) : c * y = y * c := by
  rw [mem_centerSet_iff] at hc
  apply ext
  · simp [mul_coeff, hc, mul_comm]
  · simp [mul_idx, hc]

/-- Every element of `centerSet` lies in the loop nucleus `Loop.nucleus A`. -/
theorem centerSet_subset_nucleus {γ : Fin m → Fin n → Z} :
    (centerSet : Set (CentralProduct F m n Z hneg γ)) ⊆
      Loop.nucleus (CentralProduct F m n Z hneg γ) := by
  intro c hc
  rw [mem_centerSet_iff] at hc
  rw [Loop.mem_nucleus_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · apply ext
    · simp only [mul_coeff, mul_idx, hc, prodMulCoeff_zero_left, xorIdx_zero_left, mul_one]
      ac_rfl
    · simp only [mul_idx, hc, xorIdx_zero_left]
  · apply ext
    · simp only [mul_coeff, mul_idx, hc, prodMulCoeff_zero_left, prodMulCoeff_zero_right,
        xorIdx_zero_left, xorIdx_zero_right, mul_one]
      ac_rfl
    · simp only [mul_idx, hc, xorIdx_zero_left, xorIdx_zero_right]
  · apply ext
    · simp only [mul_coeff, mul_idx, hc, prodMulCoeff_zero_right, xorIdx_zero_right, mul_one]
      ac_rfl
    · simp only [mul_idx, hc, xorIdx_zero_right]

/-- `centerSet` is always contained in `Loop.center (CentralProduct F m n Z hneg γ)`. -/
theorem centerSet_subset_center {γ : Fin m → Fin n → Z} :
    (centerSet : Set (CentralProduct F m n Z hneg γ)) ⊆
      Loop.center (CentralProduct F m n Z hneg γ) :=
  fun _ hc ↦ ⟨centerSet_subset_nucleus hc, mul_comm_of_mem_centerSet hc⟩

/-- For `n ≥ 2` and `char(F) ≠ 2`, an element of `D_1 ∗ ⋯ ∗ D_m` commutes with every element if and
only if it lies in `Z = centerSet`. -/
theorem forall_mul_comm_iff_mem_centerSet {γ : Fin m → Fin n → Z}
    (h2 : (2 : F) ≠ 0) (hn : 2 ≤ n) (x : CentralProduct F m n Z hneg γ) :
    (∀ y : CentralProduct F m n Z hneg γ, x * y = y * x) ↔ x ∈ centerSet := by
  constructor
  · intro hcomm
    by_contra hx
    rw [mem_centerSet_iff] at hx
    have hex : ∃ r : Fin m, x.idx r ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    rcases hex with ⟨r, hxr⟩
    have h2pow : 2 < 2 ^ n := by
      calc
        2 < 2 ^ 2 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    let w₁ : Fin (2 ^ n) := ⟨1, by omega⟩
    let w₂ : Fin (2 ^ n) := ⟨2, h2pow⟩
    have hw₁0 : w₁ ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      change 1 = 0 at this
      omega
    have hw₂0 : w₂ ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      change 2 = 0 at this
      omega
    have hw₁₂ : w₁ ≠ w₂ := by
      intro h
      have := congrArg Fin.val h
      change 1 = 2 at this
      omega
    obtain ⟨w, hw0, hwx⟩ : ∃ w : Fin (2 ^ n), w ≠ 0 ∧ x.idx r ≠ w := by
      by_cases h1 : x.idx r = w₁
      · exact ⟨w₂, hw₂0, h1 ▸ hw₁₂⟩
      · exact ⟨w₁, hw₁0, h1⟩
    let y : CentralProduct F m n Z hneg γ := ⟨1, singleIdx r w⟩
    have hev := (mul_comm_iff_even_anticommCount h2 x y).mp (hcomm y)
    have hfilter :
        (Finset.univ.filter fun s : Fin m ↦ idxAnticomm (x.idx s) (y.idx s) = true) = {r} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hs
        rw [idxAnticomm_eq_true_iff] at hs
        by_contra hsr
        have hy0 : y.idx s = 0 := singleIdx_of_ne w hsr
        exact hs.2.1 hy0
      · rintro rfl
        rw [idxAnticomm_eq_true_iff]
        exact ⟨hxr, by simpa [y] using hw0, by simpa [y] using hwx⟩
    have hcount : anticommCount x.idx y.idx = 1 := by
      rw [anticommCount_def, hfilter, Finset.card_singleton]
    rw [hcount] at hev
    exact Nat.not_even_one hev
  · exact mul_comm_of_mem_centerSet

/-- For `n ≥ 2` and `char(F) ≠ 2`, the loop center of `D_1 ∗ ⋯ ∗ D_m` is precisely `Z = centerSet`
(`jonas18583.tex`, §2, L47; §3, L60). -/
theorem center_eq_centerSet {γ : Fin m → Fin n → Z} (h2 : (2 : F) ≠ 0) (hn : 2 ≤ n) :
    Loop.center (CentralProduct F m n Z hneg γ) = centerSet := by
  ext x
  constructor
  · intro hx
    exact (forall_mul_comm_iff_mem_centerSet h2 hn x).mp hx.2
  · intro hx
    exact centerSet_subset_center hx

/-- For `n ≥ 2` and `char(F) ≠ 2`, the `2`-factor central product `CentralProduct F 2 n Z hneg γ`
is canonically isomorphic to the general loop central product `LoopCentralProduct` of
`D_0 = CayleyDicksonLoop F n Z hneg (γ 0)` and `D_1 = CayleyDicksonLoop F n Z hneg (γ 1)` along
their centers `Loop.center D_i = CayleyDicksonLoop.scalarSet` (`jonas18583.tex`, §2, L47). -/
theorem centralProduct_two_mulEquiv_loopCentralProduct (h2 : (2 : F) ≠ 0) (hn : 2 ≤ n)
    (γ : Fin 2 → Fin n → Z) :
    ∃ (θ : @MulEquiv
        (Loop.center (CayleyDicksonLoop F n Z hneg (γ 0)))
        (Loop.center (CayleyDicksonLoop F n Z hneg (γ 1)))
        (LoopCentralProduct.centralSubloopGroup Loop.isSubloop_center Set.Subset.rfl).toMul
        (LoopCentralProduct.centralSubloopGroup Loop.isSubloop_center Set.Subset.rfl).toMul),
      (∀ z : Z,
        θ ⟨CayleyDicksonLoop.scalarEmbed z,
            CayleyDicksonLoop.scalarSet_subset_center
              (CayleyDicksonLoop.mem_scalarSet_iff.mpr
                (CayleyDicksonLoop.scalarEmbed_idx z))⟩ =
          ⟨CayleyDicksonLoop.scalarEmbed z,
            CayleyDicksonLoop.scalarSet_subset_center
              (CayleyDicksonLoop.mem_scalarSet_iff.mpr
                (CayleyDicksonLoop.scalarEmbed_idx z))⟩) ∧
      ∃ e : CentralProduct F 2 n Z hneg γ ≃*
          LoopCentralProduct
            (L₁ := CayleyDicksonLoop F n Z hneg (γ 0))
            (L₂ := CayleyDicksonLoop F n Z hneg (γ 1))
            Loop.isSubloop_center Set.Subset.rfl
            Loop.isSubloop_center Set.Subset.rfl θ,
        (∀ a : CayleyDicksonLoop F n Z hneg (γ 0),
          e (factorEmbed 0 a) =
            LoopCentralProduct.inl
              Loop.isSubloop_center Set.Subset.rfl
              Loop.isSubloop_center Set.Subset.rfl θ a) ∧
        (∀ b : CayleyDicksonLoop F n Z hneg (γ 1),
          e (factorEmbed 1 b) =
            LoopCentralProduct.inr
              Loop.isSubloop_center Set.Subset.rfl
              Loop.isSubloop_center Set.Subset.rfl θ b) := by
  let D₀ := CayleyDicksonLoop F n Z hneg (γ 0)
  let D₁ := CayleyDicksonLoop F n Z hneg (γ 1)
  have hZ₀ : Loop.center D₀ = CayleyDicksonLoop.scalarSet :=
    CayleyDicksonLoop.center_eq_scalarSet h2 hn
  have hZ₁ : Loop.center D₁ = CayleyDicksonLoop.scalarSet :=
    CayleyDicksonLoop.center_eq_scalarSet h2 hn
  let inst₀ :=
    LoopCentralProduct.centralSubloopGroup (L := D₀) Loop.isSubloop_center Set.Subset.rfl
  let inst₁ :=
    LoopCentralProduct.centralSubloopGroup (L := D₁) Loop.isSubloop_center Set.Subset.rfl
  let θ : @MulEquiv (Loop.center D₀) (Loop.center D₁) inst₀.toMul inst₁.toMul :=
    { toFun := fun x ↦
        ⟨CayleyDicksonLoop.scalarEmbed x.1.coeff,
          CayleyDicksonLoop.scalarSet_subset_center
            (CayleyDicksonLoop.mem_scalarSet_iff.mpr
              (CayleyDicksonLoop.scalarEmbed_idx x.1.coeff))⟩
      invFun := fun y ↦
        ⟨CayleyDicksonLoop.scalarEmbed y.1.coeff,
          CayleyDicksonLoop.scalarSet_subset_center
            (CayleyDicksonLoop.mem_scalarSet_iff.mpr
              (CayleyDicksonLoop.scalarEmbed_idx y.1.coeff))⟩
      left_inv := fun x ↦ by
        have hx0 : x.1.idx = 0 := CayleyDicksonLoop.mem_scalarSet_iff.mp (hZ₀ ▸ x.2)
        apply Subtype.ext
        apply CayleyDicksonLoop.ext
        · simp only [CayleyDicksonLoop.scalarEmbed_coeff]
        · simp only [CayleyDicksonLoop.scalarEmbed_idx, hx0]
      right_inv := fun y ↦ by
        have hy0 : y.1.idx = 0 := CayleyDicksonLoop.mem_scalarSet_iff.mp (hZ₁ ▸ y.2)
        apply Subtype.ext
        apply CayleyDicksonLoop.ext
        · simp only [CayleyDicksonLoop.scalarEmbed_coeff]
        · simp only [CayleyDicksonLoop.scalarEmbed_idx, hy0]
      map_mul' := fun x y ↦ by
        have hx0 : x.1.idx = 0 := CayleyDicksonLoop.mem_scalarSet_iff.mp (hZ₀ ▸ x.2)
        have hy0 : y.1.idx = 0 := CayleyDicksonLoop.mem_scalarSet_iff.mp (hZ₀ ▸ y.2)
        apply Subtype.ext
        apply CayleyDicksonLoop.ext
        · dsimp only
          rw [CayleyDicksonLoop.scalarEmbed_coeff,
            LoopCentralProduct.coe_mul_centralSubloopGroup,
            LoopCentralProduct.coe_mul_centralSubloopGroup,
            CayleyDicksonLoop.mul_coeff, CayleyDicksonLoop.mul_coeff]
          simp only [CayleyDicksonLoop.scalarEmbed_coeff, CayleyDicksonLoop.scalarEmbed_idx,
            Fin.val_zero]
          rw [hx0, hy0, Fin.val_zero,
            loopMulCoeff_zero_left hneg (γ 0) (Nat.two_pow_pos n),
            loopMulCoeff_zero_left hneg (γ 1) (Nat.two_pow_pos n)]
        · dsimp only
          rw [CayleyDicksonLoop.scalarEmbed_idx,
            LoopCentralProduct.coe_mul_centralSubloopGroup]
          apply Fin.ext
          rw [CayleyDicksonLoop.mul_idx_val, CayleyDicksonLoop.scalarEmbed_idx,
            CayleyDicksonLoop.scalarEmbed_idx, Fin.val_zero, Nat.xor_zero] }
  have hf_eq : ∀ (a : D₀) (b : D₁),
      factorEmbed 0 a * factorEmbed 1 b =
        (⟨a.coeff * b.coeff, fun r : Fin 2 ↦ if r = 0 then a.idx else b.idx⟩ :
          CentralProduct F 2 n Z hneg γ) := by
    intro a b
    apply ext
    · have hprod : prodMulCoeff hneg γ (singleIdx 0 a.idx) (singleIdx 1 b.idx) = 1 := by
        rw [prodMulCoeff_def, Fin.prod_univ_two]
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have h0 : loopMulCoeff hneg (γ 0)
            (singleIdx (0 : Fin 2) a.idx 0).val (singleIdx (1 : Fin 2) b.idx 0).val = 1 := by
          rw [singleIdx_same, singleIdx_of_ne _ h01, Fin.val_zero]
          exact loopMulCoeff_zero_right hneg (γ 0) a.idx.isLt
        have h1 : loopMulCoeff hneg (γ 1)
            (singleIdx (0 : Fin 2) a.idx 1).val (singleIdx (1 : Fin 2) b.idx 1).val = 1 := by
          rw [singleIdx_of_ne _ h10, singleIdx_same, Fin.val_zero]
          exact loopMulCoeff_zero_left hneg (γ 1) b.idx.isLt
        rw [h0, h1, mul_one]
      rw [mul_coeff, factorEmbed_coeff, factorEmbed_coeff, factorEmbed_idx, factorEmbed_idx,
        hprod, mul_one]
    · funext r
      fin_cases r
      · apply Fin.ext
        simp [mul_idx, xorIdx_apply_val, factorEmbed_idx, singleIdx_same]
      · apply Fin.ext
        simp [mul_idx, xorIdx_apply_val, factorEmbed_idx, singleIdx_same]
  let fHom : D₀ × D₁ →* CentralProduct F 2 n Z hneg γ :=
    { toFun := fun p ↦ factorEmbed 0 p.1 * factorEmbed 1 p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        change factorEmbed 0 (p.1 * q.1) * factorEmbed 1 (p.2 * q.2) =
          (factorEmbed 0 p.1 * factorEmbed 1 p.2) * (factorEmbed 0 q.1 * factorEmbed 1 q.2)
        rw [hf_eq, hf_eq, hf_eq]
        apply ext
        · have hprod :
              prodMulCoeff hneg γ
                  (fun r : Fin 2 ↦ if r = 0 then p.1.idx else p.2.idx)
                  (fun r : Fin 2 ↦ if r = 0 then q.1.idx else q.2.idx) =
                loopMulCoeff hneg (γ 0) p.1.idx.val q.1.idx.val *
                  loopMulCoeff hneg (γ 1) p.2.idx.val q.2.idx.val := by
            rw [prodMulCoeff_def, Fin.prod_univ_two]
            rfl
          simp only [mul_coeff, hprod]
          rw [CayleyDicksonLoop.mul_coeff, CayleyDicksonLoop.mul_coeff]
          ac_rfl
        · funext r
          fin_cases r
          · apply Fin.ext
            simp only [mul_idx, xorIdx_apply_val, Fin.mk_eq_zero, eq_self, ↓reduceIte]
            exact CayleyDicksonLoop.mul_idx_val p.1 q.1
          · apply Fin.ext
            simp only [mul_idx, xorIdx_apply_val, Fin.mk_eq_zero, Nat.one_ne_zero, ↓reduceIte]
            exact CayleyDicksonLoop.mul_idx_val p.2 q.2 }
  have hf_ker : ∀ p ∈
      LoopCentralProduct.centralDiag Loop.isSubloop_center Set.Subset.rfl
        Loop.isSubloop_center Set.Subset.rfl θ,
      fHom p = 1 := by
    intro p hp
    rw [LoopCentralProduct.mem_centralDiag_iff] at hp
    rcases hp with ⟨z, rfl⟩
    let θzInv : Loop.center D₁ := @Inv.inv _ inst₁.toInv (θ z)
    have hz0 : z.1.idx = 0 := CayleyDicksonLoop.mem_scalarSet_iff.mp (hZ₀ ▸ z.2)
    have hinv_idx : (θzInv : D₁).idx = 0 :=
      CayleyDicksonLoop.mem_scalarSet_iff.mp (hZ₁ ▸ θzInv.2)
    have hmul_one :
        @HMul.hMul _ _ _ (@instHMul _ inst₁.toMul) θzInv (θ z) =
          @OfNat.ofNat _ 1 (@One.toOfNat1 _ inst₁.toOne) :=
      @inv_mul_cancel _ inst₁ (θ z)
    have hcoeff_inv : (θzInv : D₁).coeff * z.1.coeff = 1 := by
      have hmc := congrArg (fun w : Loop.center D₁ ↦ w.1.coeff) hmul_one
      rw [LoopCentralProduct.coe_mul_centralSubloopGroup,
        LoopCentralProduct.coe_one_centralSubloopGroup, CayleyDicksonLoop.mul_coeff,
        CayleyDicksonLoop.one_coeff] at hmc
      have hθc : ((θ z : Loop.center D₁) : D₁).coeff = z.1.coeff :=
        CayleyDicksonLoop.scalarEmbed_coeff z.1.coeff
      have hθi : ((θ z : Loop.center D₁) : D₁).idx = 0 :=
        CayleyDicksonLoop.scalarEmbed_idx z.1.coeff
      rw [hθc, hθi, hinv_idx, Fin.val_zero,
        loopMulCoeff_zero_left hneg (γ 1) (Nat.two_pow_pos n), mul_one] at hmc
      exact hmc
    change factorEmbed 0 z.1 * factorEmbed 1 (θzInv : D₁) = 1
    rw [hf_eq]
    apply ext
    · change z.1.coeff * (θzInv : D₁).coeff = 1
      rw [mul_comm, hcoeff_inv]
    · funext r
      fin_cases r
      · exact hz0
      · exact hinv_idx
  let g :=
    LoopCentralProduct.liftProd Loop.isSubloop_center Set.Subset.rfl
      Loop.isSubloop_center Set.Subset.rfl θ fHom hf_ker
  let toCP : CentralProduct F 2 n Z hneg γ →
      LoopCentralProduct Loop.isSubloop_center Set.Subset.rfl
        Loop.isSubloop_center Set.Subset.rfl θ :=
    fun x ↦
      LoopCentralProduct.inl Loop.isSubloop_center Set.Subset.rfl
        Loop.isSubloop_center Set.Subset.rfl θ ⟨x.coeff, x.idx 0⟩ *
      LoopCentralProduct.inr Loop.isSubloop_center Set.Subset.rfl
        Loop.isSubloop_center Set.Subset.rfl θ ⟨1, x.idx 1⟩
  let eInv :
      LoopCentralProduct Loop.isSubloop_center Set.Subset.rfl
        Loop.isSubloop_center Set.Subset.rfl θ ≃* CentralProduct F 2 n Z hneg γ :=
    { toFun := g
      invFun := toCP
      left_inv := fun q ↦ by
        obtain ⟨⟨a, b⟩, rfl⟩ := LoopCentralProduct.mkHom_surjective
          Loop.isSubloop_center Set.Subset.rfl Loop.isSubloop_center Set.Subset.rfl θ q
        dsimp only [toCP, g]
        rw [LoopCentralProduct.liftProd_mkHom]
        have hfab : fHom (a, b) =
            (⟨a.coeff * b.coeff, fun r : Fin 2 ↦ if r = 0 then a.idx else b.idx⟩ :
              CentralProduct F 2 n Z hneg γ) := hf_eq a b
        have hc_eq : (⟨(fHom (a, b)).coeff, (fHom (a, b)).idx 0⟩ : D₀) =
            a * CayleyDicksonLoop.scalarEmbed b.coeff := by
          rw [hfab]
          apply CayleyDicksonLoop.ext
          · rw [CayleyDicksonLoop.mul_coeff, CayleyDicksonLoop.scalarEmbed_coeff,
              CayleyDicksonLoop.scalarEmbed_idx, Fin.val_zero,
              loopMulCoeff_zero_right hneg (γ 0) a.idx.isLt, mul_one]
          · apply Fin.ext
            rw [CayleyDicksonLoop.mul_idx_val, CayleyDicksonLoop.scalarEmbed_idx,
              Fin.val_zero, Nat.xor_zero]
            rfl
        have hb_eq : CayleyDicksonLoop.scalarEmbed b.coeff *
            (⟨1, (fHom (a, b)).idx 1⟩ : D₁) = b := by
          rw [hfab]
          apply CayleyDicksonLoop.ext
          · rw [CayleyDicksonLoop.mul_coeff, CayleyDicksonLoop.scalarEmbed_coeff,
              CayleyDicksonLoop.scalarEmbed_idx, Fin.val_zero]
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            dsimp only
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h10),
              loopMulCoeff_zero_left hneg (γ 1) b.idx.isLt, mul_one, mul_one]
          · apply Fin.ext
            rw [CayleyDicksonLoop.mul_idx_val, CayleyDicksonLoop.scalarEmbed_idx,
              Fin.val_zero, Nat.zero_xor]
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            dsimp only
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h10)]
        rw [hc_eq, map_mul]
        let z₀ : Loop.center D₀ :=
          ⟨CayleyDicksonLoop.scalarEmbed b.coeff,
            CayleyDicksonLoop.scalarSet_subset_center
              (CayleyDicksonLoop.mem_scalarSet_iff.mpr
                (CayleyDicksonLoop.scalarEmbed_idx b.coeff))⟩
        have hz₀_mem : LoopCentralProduct.inl Loop.isSubloop_center Set.Subset.rfl
            Loop.isSubloop_center Set.Subset.rfl θ (z₀ : D₀) ∈
            Loop.center (LoopCentralProduct Loop.isSubloop_center Set.Subset.rfl
              Loop.isSubloop_center Set.Subset.rfl θ) :=
          LoopCentralProduct.inl_coe_mem_center Loop.isSubloop_center Set.Subset.rfl
            Loop.isSubloop_center Set.Subset.rfl θ z₀
        have hmid := (Loop.mem_nucleus_iff.mp hz₀_mem.1).2.1
          (LoopCentralProduct.inl Loop.isSubloop_center Set.Subset.rfl
            Loop.isSubloop_center Set.Subset.rfl θ a)
          (LoopCentralProduct.inr Loop.isSubloop_center Set.Subset.rfl
            Loop.isSubloop_center Set.Subset.rfl θ ⟨1, (fHom (a, b)).idx 1⟩)
        change (LoopCentralProduct.inl _ _ _ _ θ a *
              LoopCentralProduct.inl _ _ _ _ θ (z₀ : D₀)) *
            LoopCentralProduct.inr _ _ _ _ θ ⟨1, (fHom (a, b)).idx 1⟩ =
          LoopCentralProduct.mkHom _ _ _ _ θ (a, b)
        rw [hmid, LoopCentralProduct.inl_coe_eq_inr_theta Loop.isSubloop_center Set.Subset.rfl
            Loop.isSubloop_center Set.Subset.rfl θ z₀]
        have hθz₀ : ((θ z₀ : Loop.center D₁) : D₁) = CayleyDicksonLoop.scalarEmbed b.coeff := by
          change CayleyDicksonLoop.scalarEmbed (CayleyDicksonLoop.scalarEmbed b.coeff).coeff = _
          rw [CayleyDicksonLoop.scalarEmbed_coeff]
        rw [hθz₀, ← map_mul, hb_eq, LoopCentralProduct.inl_mul_inr_eq_mkHom]
      right_inv := fun x ↦ by
        dsimp only [toCP, g]
        rw [LoopCentralProduct.inl_mul_inr_eq_mkHom, LoopCentralProduct.liftProd_mkHom]
        change factorEmbed 0 ⟨x.coeff, x.idx 0⟩ * factorEmbed 1 ⟨1, x.idx 1⟩ = x
        rw [hf_eq]
        apply ext
        · exact mul_one x.coeff
        · funext r
          fin_cases r <;> rfl
      map_mul' := map_mul g }
  refine ⟨θ, fun z ↦ ?_, eInv.symm, fun a ↦ ?_, fun b ↦ ?_⟩
  · apply Subtype.ext
    change CayleyDicksonLoop.scalarEmbed (CayleyDicksonLoop.scalarEmbed z).coeff =
      CayleyDicksonLoop.scalarEmbed z
    rw [CayleyDicksonLoop.scalarEmbed_coeff]
  · change toCP (factorEmbed 0 a) = _
    dsimp only [toCP]
    have h0 : (⟨(factorEmbed 0 a).coeff, (factorEmbed 0 a).idx 0⟩ : D₀) = a := by
      apply CayleyDicksonLoop.ext <;> simp
    have h1 : (⟨1, (factorEmbed 0 a).idx 1⟩ : D₁) = 1 := by
      apply CayleyDicksonLoop.ext <;> simp
    rw [h0, h1, map_one, mul_one]
  · change toCP (factorEmbed 1 b) = _
    dsimp only [toCP]
    have h0 : (⟨(factorEmbed 1 b).coeff, (factorEmbed 1 b).idx 0⟩ : D₀) =
        CayleyDicksonLoop.scalarEmbed b.coeff := by
      apply CayleyDicksonLoop.ext <;> simp
    have h1' : CayleyDicksonLoop.scalarEmbed b.coeff *
        (⟨1, (factorEmbed 1 b).idx 1⟩ : D₁) = b := by
      apply CayleyDicksonLoop.ext
      · rw [CayleyDicksonLoop.mul_coeff, CayleyDicksonLoop.scalarEmbed_coeff,
          CayleyDicksonLoop.scalarEmbed_idx, Fin.val_zero, factorEmbed_idx, singleIdx_same,
          loopMulCoeff_zero_left hneg (γ 1) b.idx.isLt, mul_one, mul_one]
      · apply Fin.ext
        rw [CayleyDicksonLoop.mul_idx_val, CayleyDicksonLoop.scalarEmbed_idx,
          Fin.val_zero, Nat.zero_xor, factorEmbed_idx, singleIdx_same]
    let z₀ : Loop.center D₀ :=
      ⟨CayleyDicksonLoop.scalarEmbed b.coeff,
        CayleyDicksonLoop.scalarSet_subset_center
          (CayleyDicksonLoop.mem_scalarSet_iff.mpr
            (CayleyDicksonLoop.scalarEmbed_idx b.coeff))⟩
    rw [h0]
    change LoopCentralProduct.inl _ _ _ _ θ (z₀ : D₀) *
        LoopCentralProduct.inr _ _ _ _ θ ⟨1, (factorEmbed 1 b).idx 1⟩ =
      LoopCentralProduct.inr _ _ _ _ θ b
    rw [LoopCentralProduct.inl_coe_eq_inr_theta Loop.isSubloop_center Set.Subset.rfl
      Loop.isSubloop_center Set.Subset.rfl θ z₀]
    have hθz₀ : ((θ z₀ : Loop.center D₁) : D₁) = CayleyDicksonLoop.scalarEmbed b.coeff := by
      change CayleyDicksonLoop.scalarEmbed (CayleyDicksonLoop.scalarEmbed b.coeff).coeff = _
      rw [CayleyDicksonLoop.scalarEmbed_coeff]
    rw [hθz₀, ← map_mul, h1']

/-! ### 2. Induced quotient bijection and rank preservation under isomorphisms (`n ≥ 3`) -/

section Isomorphism

variable {γ δ : Fin m → Fin n → Z}

theorem mulEquiv_mem_centerSet_iff (h2 : (2 : F) ≠ 0) (hn : 2 ≤ n)
    (φ : CentralProduct F m n Z hneg γ ≃* CentralProduct F m n Z hneg δ)
    (x : CentralProduct F m n Z hneg γ) :
    φ x ∈ centerSet ↔ x ∈ centerSet := by
  rw [← forall_mul_comm_iff_mem_centerSet h2 hn, ← forall_mul_comm_iff_mem_centerSet h2 hn]
  constructor
  · intro h y
    apply φ.injective
    rw [map_mul, map_mul]
    exact h (φ y)
  · intro h w
    obtain ⟨y, rfl⟩ := φ.surjective w
    rw [← map_mul, ← map_mul, h y]

theorem mulEquiv_toQuotZ_eq_iff (h2 : (2 : F) ≠ 0) (hn : 2 ≤ n)
    (φ : CentralProduct F m n Z hneg γ ≃* CentralProduct F m n Z hneg δ)
    (x y : CentralProduct F m n Z hneg γ) :
    toQuotZ (φ x) = toQuotZ (φ y) ↔ toQuotZ x = toQuotZ y := by
  have hiff : ∀ {γ' : Fin m → Fin n → Z} (a b : CentralProduct F m n Z hneg γ'),
      toQuotZ a = toQuotZ b ↔ ∃ c ∈ centerSet, b = c * a := by
    intro γ' a b
    rw [toQuotZ_eq_iff]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨centerEmbed z, by rw [← range_centerEmbed_eq_centerSet]; exact ⟨z, rfl⟩, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      rw [← range_centerEmbed_eq_centerSet] at hc
      rcases hc with ⟨z, rfl⟩
      exact ⟨z, rfl⟩
  rw [hiff, hiff]
  constructor
  · rintro ⟨c, hc, heq⟩
    refine ⟨φ.symm c, ?_, ?_⟩
    · have hmem : φ (φ.symm c) ∈ centerSet := by simpa using hc
      exact (mulEquiv_mem_centerSet_iff h2 hn φ (φ.symm c)).mp hmem
    · apply φ.injective
      rw [map_mul, φ.apply_symm_apply, heq]
  · rintro ⟨c, hc, rfl⟩
    exact ⟨φ c, (mulEquiv_mem_centerSet_iff h2 hn φ c).mpr hc, map_mul φ c x⟩

/-- The bijection on `QuotZ m n = A / Z` induced by a loop isomorphism `φ : A ≃* B` when `n ≥ 2`
and `char(F) ≠ 2`. -/
def inducedQuotEquiv (h2 : (2 : F) ≠ 0) (hn : 2 ≤ n)
    (φ : CentralProduct F m n Z hneg γ ≃* CentralProduct F m n Z hneg δ) :
    QuotZ m n ≃ QuotZ m n where
  toFun v := (φ ⟨1, v⟩).idx
  invFun w := (φ.symm ⟨1, w⟩).idx
  left_inv v := by
    have hq : toQuotZ (⟨1, (φ ⟨1, v⟩).idx⟩ : CentralProduct F m n Z hneg δ) =
        toQuotZ (φ ⟨1, v⟩) := by
      simp [toQuotZ_apply]
    have hq' := (mulEquiv_toQuotZ_eq_iff h2 hn φ.symm _ _).mpr hq
    simpa [toQuotZ_apply] using hq'
  right_inv w := by
    have hq : toQuotZ (⟨1, (φ.symm ⟨1, w⟩).idx⟩ : CentralProduct F m n Z hneg γ) =
        toQuotZ (φ.symm ⟨1, w⟩) := by
      simp [toQuotZ_apply]
    have hq' := (mulEquiv_toQuotZ_eq_iff h2 hn φ _ _).mpr hq
    simpa [toQuotZ_apply] using hq'

theorem card_commutantQuot_map (h2 : (2 : F) ≠ 0) (hn : 2 ≤ n)
    (φ : CentralProduct F m n Z hneg γ ≃* CentralProduct F m n Z hneg δ)
    (y : CentralProduct F m n Z hneg γ) :
    (commutantQuot (φ y)).card = (commutantQuot y).card := by
  let e := inducedQuotEquiv h2 hn φ
  have hmem : ∀ v : QuotZ m n, v ∈ commutantQuot y ↔ e v ∈ commutantQuot (φ y) := by
    intro v
    have hcomm_iff : y * ⟨1, v⟩ = ⟨1, v⟩ * y ↔ φ y * φ ⟨1, v⟩ = φ ⟨1, v⟩ * φ y := by
      constructor
      · intro h
        rw [← map_mul, ← map_mul, h]
      · intro h
        apply φ.injective
        rw [map_mul, map_mul]
        exact h
    rw [mem_commutantQuot_iff, hcomm_iff, ← mem_commutant_iff,
      mem_commutant_iff_toQuotZ_mem_commutantQuot, toQuotZ_apply]
    rfl
  refine Finset.card_bij (fun v _ ↦ e.symm v) ?_ ?_ ?_
  · intro v hv
    exact (hmem (e.symm v)).mpr (by simpa using hv)
  · intro v₁ _ v₂ _ h
    exact e.symm.injective h
  · intro u hu
    exact ⟨e u, (hmem u).mp hu, e.symm_apply_apply u⟩

/-- For `n ≥ 3`, the sequence `c_k = |b_k - 1/2| = (1/2) · |2p - 1|^k` (with `p = 1 / 2^{n - 1}`)
is strictly decreasing (`jonas18583.tex`, §3, proof of Theorem 3.6, L150). -/
theorem strictAnti_abs_commutantQuot_ratio_sub_half (hn : 3 ≤ n) :
    let p : ℚ := 1 / (2 : ℚ) ^ (n - 1)
    StrictAnti (fun k : ℕ ↦ (1 / 2 : ℚ) * |2 * p - 1| ^ k) := by
  intro p
  have h2pow : (4 : ℚ) ≤ (2 : ℚ) ^ (n - 1) := by
    have hnat : 2 ^ 2 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hnat
  have hp_pos : (0 : ℚ) < p := by dsimp [p]; positivity
  have hp_le : p ≤ 1 / 4 := by
    dsimp [p]
    rw [one_div_le_one_div (by positivity) (by positivity)]
    exact h2pow
  have hneg_val : 2 * p - 1 < 0 := by linarith
  have habs_pos : 0 < |2 * p - 1| := abs_pos.mpr (ne_of_lt hneg_val)
  have habs_lt_one : |2 * p - 1| < 1 := by
    rw [abs_of_neg hneg_val]
    linarith
  intro a b hab
  have hpow : |2 * p - 1| ^ b < |2 * p - 1| ^ a :=
    pow_lt_pow_right_of_lt_one₀ habs_pos habs_lt_one hab
  linarith

/-- Every loop isomorphism `φ : D_1 ∗ ⋯ ∗ D_m ≃* E_1 ∗ ⋯ ∗ E_m` preserves element rank when
`n ≥ 3` and `char(F) ≠ 2` (`jonas18583.tex`, §3, L150). -/
theorem rank_map_eq (h2 : (2 : F) ≠ 0) (hn : 3 ≤ n)
    (φ : CentralProduct F m n Z hneg γ ≃* CentralProduct F m n Z hneg δ)
    (y : CentralProduct F m n Z hneg γ) :
    rank (φ y) = rank y := by
  have hn2 : 2 ≤ n := by omega
  have hcard := card_commutantQuot_map h2 hn2 φ y
  have h1 := card_commutantQuot_div_eq_of_rank h2 y rfl
  have h2' := card_commutantQuot_div_eq_of_rank h2 (φ y) rfl
  rw [hcard] at h2'
  have heq : 1 / 2 + 1 / 2 * (2 * (1 / (2 : ℚ) ^ (n - 1)) - 1) ^ rank (φ y) =
      1 / 2 + 1 / 2 * (2 * (1 / (2 : ℚ) ^ (n - 1)) - 1) ^ rank y :=
    h2'.symm.trans h1
  set p : ℚ := 1 / (2 : ℚ) ^ (n - 1)
  have hpow_eq : (2 * p - 1) ^ rank (φ y) = (2 * p - 1) ^ rank y := by
    linarith
  have habs_eq : (1 / 2 : ℚ) * |2 * p - 1| ^ rank (φ y) =
      (1 / 2 : ℚ) * |2 * p - 1| ^ rank y := by
    rw [← abs_pow, ← abs_pow, hpow_eq]
  exact (strictAnti_abs_commutantQuot_ratio_sub_half hn).injective habs_eq

/-- For `x ∈ D_j \ Z`, the rank-`1` elements that do not commute with `x` (equivalently, that
anti-commute with `x`) are precisely the elements of `D_j \ Z⟨x⟩`
(`jonas18583.tex`, §3, L150–151). -/
private lemma rank_one_and_not_comm_iff {γ' : Fin m → Fin n → Z} (h2 : (2 : F) ≠ 0)
    {j : Fin m} {x y : CentralProduct F m n Z hneg γ'} (hx : x ∈ factorSet j \ centerSet) :
    (rank y = 1 ∧ x * y ≠ y * x) ↔
      (y ∈ factorSet j \ centerSet ∧ y.idx j ≠ x.idx j) := by
  rcases (mem_factorSet_sdiff_centerSet_iff j).mp hx with ⟨hxj, hxother⟩
  constructor
  · rintro ⟨hrank, hnc⟩
    rcases rank_eq_one_iff.mp hrank with ⟨r, hr⟩
    rcases (mem_factorSet_sdiff_centerSet_iff r).mp hr with ⟨hyr, hyother⟩
    have hrj : r = j := by
      by_contra hne
      apply hnc
      rw [mul_comm_iff_even_anticommCount h2]
      have hzero : anticommCount x.idx y.idx = 0 := by
        rw [anticommCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s _
        by_cases hsj : s = j
        · subst hsj
          rw [hyother s (Ne.symm hne), idxAnticomm_zero_right]
          decide
        · rw [hxother s hsj, idxAnticomm_zero_left]
          decide
      rw [hzero]
      exact Even.zero
    subst hrj
    refine ⟨hr, ?_⟩
    intro heq
    apply hnc
    rw [mul_comm_iff_even_anticommCount h2]
    have hzero : anticommCount x.idx y.idx = 0 := by
      rw [anticommCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _
      by_cases hsj : s = r
      · subst hsj
        rw [heq, idxAnticomm_self]
        decide
      · rw [hxother s hsj, idxAnticomm_zero_left]
        decide
    rw [hzero]
    exact Even.zero
  · rintro ⟨hy, hne⟩
    refine ⟨rank_eq_one_iff.mpr ⟨j, hy⟩, ?_⟩
    rcases (mem_factorSet_sdiff_centerSet_iff j).mp hy with ⟨hyj, hyother⟩
    intro hcomm
    have hev := (mul_comm_iff_even_anticommCount h2 x y).mp hcomm
    have hfilter :
        (Finset.univ.filter fun s : Fin m ↦ idxAnticomm (x.idx s) (y.idx s) = true) = {j} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hs
        rw [idxAnticomm_eq_true_iff] at hs
        by_contra hsj
        exact hs.1 (hxother s hsj)
      · rintro rfl
        rw [idxAnticomm_eq_true_iff]
        exact ⟨hxj, hyj, Ne.symm hne⟩
    have hcount : anticommCount x.idx y.idx = 1 := by
      rw [anticommCount_def, hfilter, Finset.card_singleton]
    rw [hcount] at hev
    exact Nat.not_even_one hev

private lemma map_factorSet_subset (h2 : (2 : F) ≠ 0) (hn : 3 ≤ n)
    (φ : CentralProduct F m n Z hneg γ ≃* CentralProduct F m n Z hneg δ)
    {j k : Fin m} {x : CentralProduct F m n Z hneg γ}
    (hx : x ∈ factorSet j \ centerSet) (hφx : φ x ∈ factorSet k \ centerSet) :
    ∀ y ∈ factorSet j, φ y ∈ factorSet k := by
  have hn2 : 2 ≤ n := by omega
  intro y hy
  by_cases hyZ : y ∈ centerSet
  · exact centerSet_subset_factorSet k ((mulEquiv_mem_centerSet_iff h2 hn2 φ y).mpr hyZ)
  · have hyj : y ∈ factorSet j \ centerSet := ⟨hy, hyZ⟩
    by_cases hidx : y.idx j = x.idx j
    · have hq : toQuotZ x = toQuotZ y := by
        rw [toQuotZ_apply, toQuotZ_apply]
        funext r
        by_cases hrj : r = j
        · subst hrj; exact hidx.symm
        · rw [(mem_factorSet_iff j).mp hx.1 r hrj, (mem_factorSet_iff j).mp hy r hrj]
      obtain ⟨z, rfl⟩ := toQuotZ_eq_iff.mp hq
      have hc : φ (centerEmbed z) ∈ centerSet :=
        (mulEquiv_mem_centerSet_iff h2 hn2 φ (centerEmbed z)).mpr
          (by rw [← range_centerEmbed_eq_centerSet]; exact ⟨z, rfl⟩)
      rw [map_mul, mem_factorSet_iff]
      intro r hrk
      have hcr : (φ (centerEmbed z)).idx r = 0 := congrFun (mem_centerSet_iff.mp hc) r
      have hxr : (φ x).idx r = 0 := (mem_factorSet_iff k).mp hφx.1 r hrk
      apply Fin.ext
      rw [mul_idx, xorIdx_apply_val, hcr, hxr]
      exact Nat.xor_self _
    · have h1 : rank y = 1 ∧ x * y ≠ y * x :=
        (rank_one_and_not_comm_iff h2 hx).mpr ⟨hyj, hidx⟩
      have h2' : rank (φ y) = 1 ∧ φ x * φ y ≠ φ y * φ x := by
        refine ⟨(rank_map_eq h2 hn φ y).trans h1.1, ?_⟩
        intro heq
        apply h1.2
        apply φ.injective
        rw [map_mul, map_mul]
        exact heq
      exact ((rank_one_and_not_comm_iff h2 hφx).mp h2').1.1

private lemma factorSet_sdiff_disjoint {γ' : Fin m → Fin n → Z} {r s : Fin m}
    {w : CentralProduct F m n Z hneg γ'}
    (hr : w ∈ factorSet r \ centerSet) (hs : w ∈ factorSet s \ centerSet) : r = s := by
  by_contra hne
  have h1 := ((mem_factorSet_sdiff_centerSet_iff r).mp hr).1
  have h2 := ((mem_factorSet_sdiff_centerSet_iff s).mp hs).2 r hne
  exact h1 h2

private lemma factorEmbed_reconstruct {γ' : Fin m → Fin n → Z} (k : Fin m)
    {w : CentralProduct F m n Z hneg γ'} (hw : w ∈ factorSet k) :
    factorEmbed k ⟨w.coeff, w.idx k⟩ = w := by
  apply ext
  · exact factorEmbed_coeff k _
  · funext r
    by_cases hrk : r = k
    · subst hrk; simp
    · simp [hrk, (mem_factorSet_iff k).mp hw r hrk]

private lemma factorEmbed_mem_factorSet {γ' : Fin m → Fin n → Z} (k : Fin m)
    (a : CayleyDicksonLoop F n Z hneg (γ' k)) :
    factorEmbed k a ∈ factorSet k :=
  (mem_factorSet_iff k).mpr fun r hr ↦ by simp [hr]

/-- **Theorem 3.6** (`jonas18583.tex`, §3, L145–151):
If `D_1, …, D_m, E_1, …, E_m` are `n`-fold Cayley–Dickson loops over `Z` with `n ≥ 3` and
`D_1 ∗ ⋯ ∗ D_m ≃* E_1 ∗ ⋯ ∗ E_m`, then there exists a permutation `σ : Equiv.Perm (Fin m)` such
that `D_j ≃* E_{σ(j)}` for all `j : Fin m`. -/
theorem exists_perm_factor_mulEquiv (h2 : (2 : F) ≠ 0) (hn : 3 ≤ n)
    (φ : CentralProduct F m n Z hneg γ ≃* CentralProduct F m n Z hneg δ) :
    ∃ σ : Equiv.Perm (Fin m),
      ∀ j : Fin m,
        Nonempty
          (CayleyDicksonLoop F n Z hneg (γ j) ≃* CayleyDicksonLoop F n Z hneg (δ (σ j))) := by
  have h1lt : 1 < 2 ^ n := by
    calc
      1 < 2 ^ 3 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  let e1 : Fin (2 ^ n) := ⟨1, h1lt⟩
  have he1 : e1 ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    change 1 = 0 at this
    omega
  let x₀ : ∀ j : Fin m, CentralProduct F m n Z hneg γ := fun j ↦ factorEmbed j ⟨1, e1⟩
  let y₀ : ∀ k : Fin m, CentralProduct F m n Z hneg δ := fun k ↦ factorEmbed k ⟨1, e1⟩
  have hx₀ : ∀ j : Fin m, x₀ j ∈ factorSet j \ centerSet := by
    intro j
    rw [mem_factorSet_sdiff_centerSet_iff]
    exact ⟨by simpa [x₀] using he1, fun r hr ↦ by simp [x₀, hr]⟩
  have hy₀ : ∀ k : Fin m, y₀ k ∈ factorSet k \ centerSet := by
    intro k
    rw [mem_factorSet_sdiff_centerSet_iff]
    exact ⟨by simpa [y₀] using he1, fun r hr ↦ by simp [y₀, hr]⟩
  have hto : ∀ j : Fin m, ∃ k : Fin m, φ (x₀ j) ∈ factorSet k \ centerSet := by
    intro j
    have hr1 : rank (φ (x₀ j)) = 1 :=
      (rank_map_eq h2 hn φ (x₀ j)).trans (rank_eq_one_iff.mpr ⟨j, hx₀ j⟩)
    exact rank_eq_one_iff.mp hr1
  have hinv : ∀ k : Fin m, ∃ j : Fin m, φ.symm (y₀ k) ∈ factorSet j \ centerSet := by
    intro k
    have hr1 : rank (φ.symm (y₀ k)) = 1 :=
      (rank_map_eq h2 hn φ.symm (y₀ k)).trans (rank_eq_one_iff.mpr ⟨k, hy₀ k⟩)
    exact rank_eq_one_iff.mp hr1
  let σFun : Fin m → Fin m := fun j ↦ Classical.choose (hto j)
  let σInv : Fin m → Fin m := fun k ↦ Classical.choose (hinv k)
  have hσFun : ∀ j : Fin m, φ (x₀ j) ∈ factorSet (σFun j) \ centerSet :=
    fun j ↦ Classical.choose_spec (hto j)
  have hσInv : ∀ k : Fin m, φ.symm (y₀ k) ∈ factorSet (σInv k) \ centerSet :=
    fun k ↦ Classical.choose_spec (hinv k)
  have hmap_sub : ∀ j : Fin m, ∀ w ∈ factorSet j, φ w ∈ factorSet (σFun j) :=
    fun j ↦ map_factorSet_subset h2 hn φ (hx₀ j) (hσFun j)
  have hsymm_sub : ∀ j : Fin m, ∀ w ∈ factorSet (σFun j), φ.symm w ∈ factorSet j := by
    intro j w hw
    have hφx : φ.symm (φ (x₀ j)) ∈ factorSet j \ centerSet := by
      simpa using hx₀ j
    exact map_factorSet_subset h2 hn φ.symm (hσFun j) hφx w hw
  have hleft : Function.LeftInverse σInv σFun := by
    intro j
    have hmem : φ.symm (y₀ (σFun j)) ∈ factorSet j \ centerSet := by
      refine ⟨hsymm_sub j (y₀ (σFun j)) (hy₀ (σFun j)).1, ?_⟩
      intro hZ
      exact (hy₀ (σFun j)).2
        ((mulEquiv_mem_centerSet_iff h2 (by omega) φ.symm (y₀ (σFun j))).mp hZ)
    exact factorSet_sdiff_disjoint (hσInv (σFun j)) hmem
  have hright : Function.RightInverse σInv σFun := by
    intro k
    have hsymm_k : ∀ w ∈ factorSet k, φ.symm w ∈ factorSet (σInv k) :=
      map_factorSet_subset h2 hn φ.symm (hy₀ k) (hσInv k)
    have hfwd_k : ∀ w ∈ factorSet (σInv k), φ w ∈ factorSet k := by
      intro w hw
      have hφy : φ (φ.symm (y₀ k)) ∈ factorSet k \ centerSet := by
        simpa using hy₀ k
      exact map_factorSet_subset h2 hn φ (hσInv k) hφy w hw
    have hmem : φ (x₀ (σInv k)) ∈ factorSet k \ centerSet := by
      refine ⟨hfwd_k (x₀ (σInv k)) (hx₀ (σInv k)).1, ?_⟩
      intro hZ
      exact (hx₀ (σInv k)).2
        ((mulEquiv_mem_centerSet_iff h2 (by omega) φ (x₀ (σInv k))).mp hZ)
    exact factorSet_sdiff_disjoint (hσFun (σInv k)) hmem
  let σ : Equiv.Perm (Fin m) := ⟨σFun, σInv, hleft, hright⟩
  refine ⟨σ, fun j ↦ ⟨{
    toFun := fun a ↦ ⟨(φ (factorEmbed j a)).coeff, (φ (factorEmbed j a)).idx (σ j)⟩
    invFun := fun b ↦ ⟨(φ.symm (factorEmbed (σ j) b)).coeff,
      (φ.symm (factorEmbed (σ j) b)).idx j⟩
    left_inv := fun a ↦ by
      dsimp only
      have h1 : φ (factorEmbed j a) ∈ factorSet (σ j) :=
        hmap_sub j _ (factorEmbed_mem_factorSet j a)
      have hrec : factorEmbed (σ j)
          ⟨(φ (factorEmbed j a)).coeff, (φ (factorEmbed j a)).idx (σ j)⟩ =
          φ (factorEmbed j a) :=
        factorEmbed_reconstruct (σ j) h1
      apply factorEmbed_injective j
      have h2' : φ.symm (φ (factorEmbed j a)) ∈ factorSet j := by
        simpa using factorEmbed_mem_factorSet j a
      rw [hrec, factorEmbed_reconstruct j h2', φ.symm_apply_apply]
    right_inv := fun b ↦ by
      dsimp only
      have h1 : φ.symm (factorEmbed (σ j) b) ∈ factorSet j :=
        hsymm_sub j _ (factorEmbed_mem_factorSet (σ j) b)
      have hrec : factorEmbed j
          ⟨(φ.symm (factorEmbed (σ j) b)).coeff, (φ.symm (factorEmbed (σ j) b)).idx j⟩ =
          φ.symm (factorEmbed (σ j) b) :=
        factorEmbed_reconstruct j h1
      apply factorEmbed_injective (σ j)
      have h2' : φ (φ.symm (factorEmbed (σ j) b)) ∈ factorSet (σ j) := by
        simpa using factorEmbed_mem_factorSet (σ j) b
      rw [hrec, factorEmbed_reconstruct (σ j) h2', φ.apply_symm_apply]
    map_mul' := fun a₁ a₂ ↦ by
      apply factorEmbed_injective (σ j)
      have h1 : φ (factorEmbed j a₁) ∈ factorSet (σ j) :=
        hmap_sub j _ (factorEmbed_mem_factorSet j a₁)
      have h2' : φ (factorEmbed j a₂) ∈ factorSet (σ j) :=
        hmap_sub j _ (factorEmbed_mem_factorSet j a₂)
      have h12 : φ (factorEmbed j (a₁ * a₂)) ∈ factorSet (σ j) :=
        hmap_sub j _ (factorEmbed_mem_factorSet j (a₁ * a₂))
      rw [factorEmbed_reconstruct (σ j) h12, map_mul, map_mul, map_mul,
        factorEmbed_reconstruct (σ j) h1, factorEmbed_reconstruct (σ j) h2'] }⟩⟩

end Isomorphism

end CentralProduct

/-! ### 4. Concrete non-vacuity witness -/

/-- Non-vacuity witness for Corollary 3.3 and Theorem 3.6 on `O_16 ∗ O_16` (`m = 2, n = 3` over
`Z = {±1} ≤ ℚˣ`): non-commutative, order `128`, commutativity degree `281 / 512`, and self-factor
rigidity (`jonas18583.tex`, §3, Corollary 3.3, L108–110; Theorem 3.6, L145–147). -/
theorem nonvacuity_centralProduct_octonions :
    let γ : Fin 2 → Fin 3 → signSubgroupRat := fun _ _ ↦ ⟨-1, neg_one_mem_signSubgroupRat⟩
    Fintype.card (KLoop 3) = 128 ∧
      ¬ Loop.IsCommutative (KLoop 3) ∧
      commutativityDegree (KLoop 3) = 281 / 512 ∧
      ((CentralProduct ℚ 2 3 signSubgroupRat neg_one_mem_signSubgroupRat γ ≃*
          CentralProduct ℚ 2 3 signSubgroupRat neg_one_mem_signSubgroupRat γ) →
        ∃ σ : Equiv.Perm (Fin 2),
          ∀ j : Fin 2,
            Nonempty
              (CayleyDicksonLoop ℚ 3 signSubgroupRat neg_one_mem_signSubgroupRat (γ j) ≃*
                CayleyDicksonLoop ℚ 3 signSubgroupRat neg_one_mem_signSubgroupRat (γ (σ j)))) := by
  have hcardZ : Fintype.card signSubgroupRat = 2 := by
    rw [Fintype.card_congr signSubgroupRatEquivBool, Fintype.card_bool]
  refine ⟨?_, not_isCommutative_KLoop (by decide), ?_, fun φ ↦
    CentralProduct.exists_perm_factor_mulEquiv (by norm_num : (2 : ℚ) ≠ 0) (by decide) φ⟩
  · rw [CentralProduct.card_eq, hcardZ]
    norm_num
  · rw [CentralProduct.commutativityDegree_centralProduct_two (by norm_num : (2 : ℚ) ≠ 0)]
    norm_num

end Papers.arxiv_2603_20495
