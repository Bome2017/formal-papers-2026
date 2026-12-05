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

public import Papers.arxiv_2603_20495.Defs

/-!
# Central Products of Cayley–Dickson Loops and Element Rank

This module formalizes the central product `A = D_1 ∗ ⋯ ∗ D_m` of `m` `n`-fold Cayley–Dickson
loops over `Z ≤ Fˣ`, its central quotient equivalence, factor embeddings, quotient
`A / Z ≅ (ℤ/2ℤ)^{mn}`, and element rank `rank_A(y)` (with well-definedness) from Sections 2–3 of
Adam Chapman and Ilan Levin, *"Central Products of Cayley-Dickson Loops"*
(`arXiv:2603.20495v3`, *Journal of Non-Associative Structures* 1(1), 2026, `jonas18583.tex`).
-/

public section

namespace Papers.arxiv_2603_20495

/-! ### Central products of `m` `n`-fold Cayley–Dickson loops (§2, L47; §3, L60–78) -/

/-- The central product `A = D_1 ∗ ⋯ ∗ D_m` of `m` `n`-fold Cayley–Dickson loops
`D_r = (γ_{r, 1}, …, γ_{r, n})_Z` (`r : Fin m`) over a common central subgroup `Z ≤ Fˣ`
(`jonas18583.tex`, §2, L47). -/
structure CentralProduct (F : Type*) [Field F] (m n : ℕ) (Z : Subgroup Fˣ)
    (hneg : (-1 : Fˣ) ∈ Z) (γ : Fin m → Fin n → Z) where
  /-- The shared central scalar factor `z ∈ Z`. -/
  coeff : Z
  /-- The tuple of binary basis indices `u ∈ (Fin (2 ^ n))^m`. -/
  idx : Fin m → Fin (2 ^ n)

namespace CentralProduct

variable {F : Type*} [Field F] {m n : ℕ} {Z : Subgroup Fˣ} {hneg : (-1 : Fˣ) ∈ Z}
  {γ : Fin m → Fin n → Z}

theorem ext {x y : CentralProduct F m n Z hneg γ}
    (hcoeff : x.coeff = y.coeff) (hidx : x.idx = y.idx) : x = y := by
  cases x
  cases y
  congr

/-- Canonical equivalence with `Z × (Fin m → Fin (2 ^ n))`. -/
def equivProd : CentralProduct F m n Z hneg γ ≃ Z × (Fin m → Fin (2 ^ n)) where
  toFun x := (x.coeff, x.idx)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivProd_apply (x : CentralProduct F m n Z hneg γ) :
    equivProd x = (x.coeff, x.idx) := by
  rfl

@[simp]
theorem equivProd_symm_apply (p : Z × (Fin m → Fin (2 ^ n))) :
    (equivProd (F := F) (m := m) (n := n) (Z := Z) (hneg := hneg) (γ := γ)).symm p =
      ⟨p.1, p.2⟩ := by
  rfl

instance instDecidableEq [DecidableEq F] :
    DecidableEq (CentralProduct F m n Z hneg γ) :=
  Equiv.decidableEq equivProd

instance instFintype [Fintype Z] : Fintype (CentralProduct F m n Z hneg γ) :=
  Fintype.ofEquiv (Z × (Fin m → Fin (2 ^ n))) equivProd.symm

instance instFinite [Finite Z] : Finite (CentralProduct F m n Z hneg γ) :=
  Finite.of_equiv (Z × (Fin m → Fin (2 ^ n))) equivProd.symm

/-- The cardinality of the central product `A = D_1 ∗ ⋯ ∗ D_m` is `|Z| · 2^{mn}`
(`jonas18583.tex`, §3, L60, L109). -/
theorem card_eq [Fintype Z] :
    Fintype.card (CentralProduct F m n Z hneg γ) = Fintype.card Z * 2 ^ (m * n) := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm m n]

instance instOne : One (CentralProduct F m n Z hneg γ) :=
  ⟨⟨1, fun _ ↦ 0⟩⟩

@[simp]
theorem one_coeff : (1 : CentralProduct F m n Z hneg γ).coeff = 1 := by
  rfl

@[simp]
theorem one_idx : (1 : CentralProduct F m n Z hneg γ).idx = fun _ ↦ 0 := by
  rfl

@[simp]
theorem one_idx_apply (r : Fin m) : (1 : CentralProduct F m n Z hneg γ).idx r = 0 := by
  rfl

instance instInhabited : Inhabited (CentralProduct F m n Z hneg γ) :=
  ⟨1⟩

/-- The product of factor multiplication coefficients `∏_{r : Fin m} σ_r(u_r, v_r) ∈ Z`. -/
def prodMulCoeff (hneg : (-1 : Fˣ) ∈ Z) (γ : Fin m → Fin n → Z)
    (u v : Fin m → Fin (2 ^ n)) : Z :=
  ∏ r : Fin m, loopMulCoeff hneg (γ r) (u r).val (v r).val

theorem prodMulCoeff_def (hneg : (-1 : Fˣ) ∈ Z) (γ : Fin m → Fin n → Z)
    (u v : Fin m → Fin (2 ^ n)) :
    prodMulCoeff hneg γ u v = ∏ r : Fin m, loopMulCoeff hneg (γ r) (u r).val (v r).val := by
  rfl

@[simp]
theorem prodMulCoeff_zero_left (v : Fin m → Fin (2 ^ n)) :
    prodMulCoeff hneg γ (fun _ ↦ 0) v = 1 := by
  dsimp [prodMulCoeff]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  exact loopMulCoeff_zero_left hneg (γ r) (v r).isLt

@[simp]
theorem prodMulCoeff_zero_right (u : Fin m → Fin (2 ^ n)) :
    prodMulCoeff hneg γ u (fun _ ↦ 0) = 1 := by
  dsimp [prodMulCoeff]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  exact loopMulCoeff_zero_right hneg (γ r) (u r).isLt

/-- Componentwise bitwise XOR of index tuples in `Fin m → Fin (2 ^ n)`. -/
def xorIdx (u v : Fin m → Fin (2 ^ n)) : Fin m → Fin (2 ^ n) :=
  fun r ↦ ⟨(u r).val ^^^ (v r).val, Nat.xor_lt_two_pow (u r).isLt (v r).isLt⟩

@[simp]
theorem xorIdx_apply_val (u v : Fin m → Fin (2 ^ n)) (r : Fin m) :
    ((xorIdx u v r : Fin (2 ^ n)) : ℕ) = (u r : ℕ) ^^^ (v r : ℕ) := by
  rfl

@[simp]
theorem xorIdx_zero_left (v : Fin m → Fin (2 ^ n)) :
    xorIdx (fun _ ↦ 0) v = v := by
  funext r
  ext
  exact Nat.zero_xor (v r).val

@[simp]
theorem xorIdx_zero_right (u : Fin m → Fin (2 ^ n)) :
    xorIdx u (fun _ ↦ 0) = u := by
  funext r
  ext
  exact Nat.xor_zero (u r).val

@[simp]
theorem xorIdx_self_cancel_left (u v : Fin m → Fin (2 ^ n)) :
    xorIdx u (xorIdx u v) = v := by
  funext r
  ext
  dsimp [xorIdx]
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

@[simp]
theorem xorIdx_self_cancel_right (u v : Fin m → Fin (2 ^ n)) :
    xorIdx (xorIdx u v) v = u := by
  funext r
  ext
  dsimp [xorIdx]
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem xorIdx_comm (u v : Fin m → Fin (2 ^ n)) :
    xorIdx u v = xorIdx v u := by
  funext r
  ext
  exact Nat.xor_comm (u r).val (v r).val

@[simp]
theorem xorIdx_self (u : Fin m → Fin (2 ^ n)) :
    xorIdx u u = fun _ ↦ 0 := by
  funext r
  ext
  exact Nat.xor_self (u r).val

instance instMul : Mul (CentralProduct F m n Z hneg γ) where
  mul x y := ⟨x.coeff * y.coeff * prodMulCoeff hneg γ x.idx y.idx, xorIdx x.idx y.idx⟩

@[simp]
theorem mul_coeff (x y : CentralProduct F m n Z hneg γ) :
    (x * y).coeff = x.coeff * y.coeff * prodMulCoeff hneg γ x.idx y.idx := by
  rfl

@[simp]
theorem mul_idx (x y : CentralProduct F m n Z hneg γ) :
    (x * y).idx = xorIdx x.idx y.idx := by
  rfl

/-- Left division `x \ y` in `CentralProduct F m n Z hneg γ`. -/
def ldiv (x y : CentralProduct F m n Z hneg γ) : CentralProduct F m n Z hneg γ :=
  ⟨x.coeff⁻¹ * y.coeff * (prodMulCoeff hneg γ x.idx (xorIdx x.idx y.idx))⁻¹,
    xorIdx x.idx y.idx⟩

/-- Right division `x / y` in `CentralProduct F m n Z hneg γ`. -/
def rdiv (x y : CentralProduct F m n Z hneg γ) : CentralProduct F m n Z hneg γ :=
  ⟨x.coeff * (prodMulCoeff hneg γ (xorIdx x.idx y.idx) y.idx)⁻¹ * y.coeff⁻¹,
    xorIdx x.idx y.idx⟩

instance instQuasigroup : Quasigroup (CentralProduct F m n Z hneg γ) where
  ldiv := ldiv
  rdiv := rdiv
  mul_ldiv_cancel x y := by
    apply ext
    · simp only [ldiv, mul_coeff]
      group
    · exact xorIdx_self_cancel_left x.idx y.idx
  ldiv_mul_cancel x y := by
    apply ext
    · simp only [ldiv, mul_coeff, mul_idx, xorIdx_self_cancel_left]
      group
    · exact xorIdx_self_cancel_left x.idx y.idx
  rdiv_mul_cancel x y := by
    apply ext
    · simp only [rdiv, mul_coeff]
      group
    · exact xorIdx_self_cancel_right x.idx y.idx
  mul_rdiv_cancel x y := by
    apply ext
    · simp only [rdiv, mul_coeff, mul_idx, xorIdx_self_cancel_right]
      group
    · exact xorIdx_self_cancel_right x.idx y.idx

@[simp]
theorem ldiv_idx (x y : CentralProduct F m n Z hneg γ) :
    (Quasigroup.ldiv x y).idx = xorIdx x.idx y.idx := by
  rfl

@[simp]
theorem rdiv_idx (x y : CentralProduct F m n Z hneg γ) :
    (Quasigroup.rdiv x y).idx = xorIdx x.idx y.idx := by
  rfl

instance instLoop : Loop (CentralProduct F m n Z hneg γ) where
  one_mul x := by
    apply ext
    · rw [mul_coeff, one_coeff, one_idx, prodMulCoeff_zero_left, mul_one, one_mul]
    · rw [mul_idx, one_idx, xorIdx_zero_left]
  mul_one x := by
    apply ext
    · rw [mul_coeff, one_coeff, one_idx, prodMulCoeff_zero_right, mul_one, mul_one]
    · rw [mul_idx, one_idx, xorIdx_zero_right]

/-- Equivalence with the direct product `(D_1 × ⋯ × D_m)` modulo the central relation identifying
tuples `(x_1, …, x_m)` and `(y_1, …, y_m)` when `x_r.idx = y_r.idx` for all `r` and
`∏_r x_r.coeff = ∏_r y_r.coeff`, i.e., modulo `{(z_1, …, z_m) ∈ Z^m | ∏_r z_r = 1}`
(`jonas18583.tex`, §2, L47). -/
def centralProductSetoid (m n : ℕ) (Z : Subgroup Fˣ)
    (hneg : (-1 : Fˣ) ∈ Z) (γ : Fin m → Fin n → Z) :
    Setoid (∀ r : Fin m, CayleyDicksonLoop F n Z hneg (γ r)) where
  r x y := (∏ r : Fin m, (x r).coeff) = (∏ r : Fin m, (y r).coeff) ∧
    ∀ r : Fin m, (x r).idx = (y r).idx
  iseqv :=
    { refl := fun _ ↦ ⟨rfl, fun _ ↦ rfl⟩
      symm := fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun r ↦ (h2 r).symm⟩
      trans := fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨h1.trans h3, fun r ↦ (h2 r).trans (h4 r)⟩ }

/-- The quotient construction `(D_1 × ⋯ × D_m) / {(z_1, …, z_m) ∈ Z^m | ∏ z_r = 1}` of the
central product (`jonas18583.tex`, §2, L47). -/
@[expose]
def CentralProductQuotient (m n : ℕ) (Z : Subgroup Fˣ)
    (hneg : (-1 : Fˣ) ∈ Z) (γ : Fin m → Fin n → Z) : Type _ :=
  Quotient (centralProductSetoid (F := F) m n Z hneg γ)

/-- Surjective multiplication-preserving quotient map from `∏_r D_r` to `CentralProduct`. -/
def fromPi (x : ∀ r : Fin m, CayleyDicksonLoop F n Z hneg (γ r)) :
    CentralProduct F m n Z hneg γ :=
  ⟨∏ r : Fin m, (x r).coeff, fun r ↦ (x r).idx⟩

theorem fromPi_eq_iff (x y : ∀ r : Fin m, CayleyDicksonLoop F n Z hneg (γ r)) :
    fromPi x = fromPi y ↔ (centralProductSetoid (F := F) m n Z hneg γ).r x y := by
  constructor
  · intro h
    exact ⟨congrArg coeff h, fun r ↦ congrFun (congrArg idx h) r⟩
  · rintro ⟨h1, h2⟩
    apply ext
    · exact h1
    · funext r
      exact h2 r

/-- `fromPi` is multiplicative: componentwise multiplication in `∏_r D_r` descends to
multiplication in `CentralProduct F m n Z hneg γ`. -/
theorem fromPi_mul (x y : ∀ r : Fin m, CayleyDicksonLoop F n Z hneg (γ r)) :
    fromPi (fun r ↦ x r * y r) = fromPi x * fromPi y := by
  apply ext
  · simp only [fromPi, mul_coeff, CayleyDicksonLoop.mul_coeff, prodMulCoeff_def,
      Finset.prod_mul_distrib]
  · funext r
    ext
    simp [fromPi, mul_idx, xorIdx]

/-- `fromPi` is surjective when `m ≥ 1` (the `0`-th coordinate absorbs the shared central factor
`z ∈ Z`). -/
theorem fromPi_surjective (hm : 0 < m) :
    Function.Surjective (fromPi (F := F) (m := m) (n := n) (Z := Z) (hneg := hneg) (γ := γ)) := by
  intro a
  let r₀ : Fin m := ⟨0, hm⟩
  refine ⟨fun r ↦ ⟨if r = r₀ then a.coeff else 1, a.idx r⟩, ?_⟩
  apply ext
  · change (∏ r : Fin m, if r = r₀ then a.coeff else 1) = a.coeff
    simp
  · funext r
    rfl

/-- Canonical bijection `(D_1 × ⋯ × D_m) / {(z_1, …, z_m) ∈ Z^m | ∏ z_r = 1} ≃ D_1 ∗ ⋯ ∗ D_m`
for `m ≥ 1` (`jonas18583.tex`, §2, L47). -/
noncomputable def quotientEquiv (hm : 0 < m) :
    CentralProductQuotient (F := F) m n Z hneg γ ≃ CentralProduct F m n Z hneg γ :=
  Equiv.ofBijective
    (Quotient.lift fromPi fun _ _ h ↦ (fromPi_eq_iff _ _).mpr h)
    ⟨by
        intro q₁ q₂ hq
        induction q₁ using Quotient.inductionOn with
        | h x =>
          induction q₂ using Quotient.inductionOn with
          | h y =>
            exact Quotient.sound ((fromPi_eq_iff x y).mp hq),
      by
        intro a
        obtain ⟨x, rfl⟩ := fromPi_surjective hm a
        exact ⟨Quotient.mk _ x, rfl⟩⟩

/-- Componentwise multiplication descended to the central quotient `CentralProductQuotient`. -/
instance instMulCentralProductQuotient :
    Mul (CentralProductQuotient (F := F) m n Z hneg γ) where
  mul := Quotient.lift₂
    (fun x y ↦ Quotient.mk (centralProductSetoid (F := F) m n Z hneg γ) (fun r ↦ x r * y r))
    (fun x₁ y₁ x₂ y₂ hx hy ↦ by
      apply Quotient.sound
      exact (fromPi_eq_iff _ _).mp
        (by rw [fromPi_mul, fromPi_mul, (fromPi_eq_iff x₁ x₂).mpr hx,
          (fromPi_eq_iff y₁ y₂).mpr hy]))

/-- Canonical multiplicative isomorphism
`(D_1 × ⋯ × D_m) / {(z_1, …, z_m) ∈ Z^m | ∏ z_r = 1} ≃* D_1 ∗ ⋯ ∗ D_m` for `m ≥ 1`
(`jonas18583.tex`, §2, L47). -/
noncomputable def quotientMulEquiv (hm : 0 < m) :
    CentralProductQuotient (F := F) m n Z hneg γ ≃* CentralProduct F m n Z hneg γ where
  toEquiv := quotientEquiv hm
  map_mul' q₁ q₂ := by
    induction q₁ using Quotient.inductionOn with
    | h x =>
      induction q₂ using Quotient.inductionOn with
      | h y =>
        exact fromPi_mul x y

/-- The central embedding `Z →* CentralProduct F m n Z hneg γ` sending `z ∈ Z` to `(z, 0)`. -/
def centerEmbed : Z →* CentralProduct F m n Z hneg γ where
  toFun z := ⟨z, fun _ ↦ 0⟩
  map_one' := rfl
  map_mul' z₁ z₂ := by
    apply ext
    · change (z₁ * z₂ : Z) = z₁ * z₂ * prodMulCoeff hneg γ (fun _ ↦ 0) (fun _ ↦ 0)
      rw [prodMulCoeff_zero_left, mul_one]
    · exact (xorIdx_zero_left _).symm

@[simp]
theorem centerEmbed_coeff (z : Z) :
    (centerEmbed z : CentralProduct F m n Z hneg γ).coeff = z := by
  rfl

@[simp]
theorem centerEmbed_idx (z : Z) :
    (centerEmbed z : CentralProduct F m n Z hneg γ).idx = fun _ ↦ 0 := by
  rfl

@[simp]
theorem centerEmbed_idx_apply (z : Z) (r : Fin m) :
    (centerEmbed z : CentralProduct F m n Z hneg γ).idx r = 0 := by
  rfl

theorem centerEmbed_injective :
    Function.Injective (centerEmbed (F := F) (m := m) (n := n) (Z := Z) (hneg := hneg)
      (γ := γ)) := by
  intro z₁ z₂ h
  exact congrArg coeff h

/-- The central subgroup `Z ⊆ A` inside `CentralProduct F m n Z hneg γ`. -/
def centerSet : Set (CentralProduct F m n Z hneg γ) :=
  {x | x.idx = fun _ ↦ 0}

@[simp]
theorem mem_centerSet_iff {x : CentralProduct F m n Z hneg γ} :
    x ∈ centerSet ↔ x.idx = fun _ ↦ 0 := by
  rfl

theorem range_centerEmbed_eq_centerSet :
    Set.range (centerEmbed (F := F) (m := m) (n := n) (Z := Z) (hneg := hneg) (γ := γ)) =
      centerSet := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro hx
    refine ⟨x.coeff, ?_⟩
    apply ext
    · rfl
    · exact hx.symm

/-- The central element `-1 ∈ CentralProduct F m n Z hneg γ`. -/
def negOne : CentralProduct F m n Z hneg γ :=
  centerEmbed ⟨-1, hneg⟩

@[simp]
theorem negOne_coeff : (negOne : CentralProduct F m n Z hneg γ).coeff = ⟨-1, hneg⟩ := by
  rfl

@[simp]
theorem negOne_idx : (negOne : CentralProduct F m n Z hneg γ).idx = fun _ ↦ 0 := by
  rfl

@[simp]
theorem negOne_idx_apply (r : Fin m) : (negOne : CentralProduct F m n Z hneg γ).idx r = 0 := by
  rfl

theorem negOne_mem_centerSet : (negOne : CentralProduct F m n Z hneg γ) ∈ centerSet := by
  rfl

theorem negOne_ne_one (h2 : (2 : F) ≠ 0) :
    (negOne : CentralProduct F m n Z hneg γ) ≠ 1 := by
  intro h
  have hF : (-1 : F) = 1 := by
    have := congrArg (fun x ↦ (((x.coeff : Z) : Fˣ) : F)) h
    simpa using this
  apply h2
  have hsum : (-1 : F) + 1 = 1 + 1 := congrArg (fun a : F ↦ a + 1) hF
  rw [neg_add_cancel, one_add_one_eq_two] at hsum
  exact hsum.symm

/-- Single-coordinate update `singleIdx k u : Fin m → Fin (2 ^ n)` placing `u` at coordinate `k`
and `0` elsewhere. -/
def singleIdx (k : Fin m) (u : Fin (2 ^ n)) : Fin m → Fin (2 ^ n) :=
  fun r ↦ if r = k then u else 0

@[simp]
theorem singleIdx_same (k : Fin m) (u : Fin (2 ^ n)) :
    singleIdx k u k = u := by
  simp [singleIdx]

@[simp]
theorem singleIdx_of_ne {k r : Fin m} (u : Fin (2 ^ n)) (h : r ≠ k) :
    singleIdx k u r = 0 := by
  simp [singleIdx, h]

@[simp]
theorem singleIdx_zero (k : Fin m) :
    singleIdx k (0 : Fin (2 ^ n)) = fun _ ↦ 0 := by
  funext r
  simp [singleIdx]

/-- Canonical factor embedding `D_k →* D_1 ∗ ⋯ ∗ D_m` of the `k`-th Cayley–Dickson loop into the
central product (`jonas18583.tex`, §2, L47; §3, L64–66). -/
def factorEmbed (k : Fin m) :
    CayleyDicksonLoop F n Z hneg (γ k) →* CentralProduct F m n Z hneg γ where
  toFun x := ⟨x.coeff, singleIdx k x.idx⟩
  map_one' := by
    apply ext
    · rfl
    · simp
  map_mul' x y := by
    apply ext
    · change (x * y).coeff =
        x.coeff * y.coeff * prodMulCoeff hneg γ (singleIdx k x.idx) (singleIdx k y.idx)
      dsimp [prodMulCoeff]
      rw [Finset.prod_eq_single k]
      · simp [singleIdx]
      · intro b _ hbk
        simp [singleIdx, hbk, loopMulCoeff_zero_left hneg (γ b) (Nat.two_pow_pos n)]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    · funext r
      by_cases hrk : r = k
      · subst hrk
        ext
        simp [xorIdx]
      · ext
        simp [xorIdx, hrk]

@[simp]
theorem factorEmbed_coeff (k : Fin m) (x : CayleyDicksonLoop F n Z hneg (γ k)) :
    (factorEmbed k x).coeff = x.coeff := by
  rfl

@[simp]
theorem factorEmbed_idx (k : Fin m) (x : CayleyDicksonLoop F n Z hneg (γ k)) :
    (factorEmbed k x).idx = singleIdx k x.idx := by
  rfl

theorem factorEmbed_injective (k : Fin m) :
    Function.Injective
      (factorEmbed (F := F) (m := m) (n := n) (Z := Z) (hneg := hneg) (γ := γ) k) := by
  intro x y h
  apply CayleyDicksonLoop.ext
  · exact congrArg coeff h
  · have hidx := congrFun (congrArg idx h) k
    simpa [singleIdx] using hidx

/-- The image `D_k ⊆ A` of the `k`-th factor inside `CentralProduct F m n Z hneg γ`. -/
def factorSet (k : Fin m) : Set (CentralProduct F m n Z hneg γ) :=
  Set.range (factorEmbed k)

theorem mem_factorSet_iff (k : Fin m) {y : CentralProduct F m n Z hneg γ} :
    y ∈ factorSet k ↔ ∀ r : Fin m, r ≠ k → y.idx r = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ r hr
    simp [singleIdx, hr]
  · intro hy
    refine ⟨⟨y.coeff, y.idx k⟩, ?_⟩
    apply ext
    · rfl
    · funext r
      by_cases hrk : r = k
      · subst hrk; simp
      · simp [hrk, hy r hrk]

theorem centerSet_subset_factorSet (k : Fin m) :
    (centerSet : Set (CentralProduct F m n Z hneg γ)) ⊆ factorSet k := by
  intro y hy
  rw [mem_factorSet_iff]
  intro r _
  exact congrFun hy r

theorem mem_factorSet_sdiff_centerSet_iff (k : Fin m)
    {y : CentralProduct F m n Z hneg γ} :
    y ∈ factorSet k \ centerSet ↔
      y.idx k ≠ 0 ∧ ∀ r : Fin m, r ≠ k → y.idx r = 0 := by
  rw [Set.mem_sdiff, mem_factorSet_iff, mem_centerSet_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    intro hk0
    apply h2
    funext r
    by_cases hrk : r = k
    · subst hrk; exact hk0
    · exact h1 r hrk
  · rintro ⟨hk, hother⟩
    refine ⟨hother, ?_⟩
    intro hzero
    exact hk (congrFun hzero k)

/-- The quotient `A / Z ≅ (ℤ/2ℤ)^{mn}` represented canonically by the index tuple
`Fin m → Fin (2 ^ n)` (`jonas18583.tex`, §3, L60). -/
abbrev QuotZ (m n : ℕ) : Type :=
  Fin m → Fin (2 ^ n)

/-- Canonical quotient projection `A → A / Z` extracting `x.idx : Fin m → Fin (2 ^ n)`
(`jonas18583.tex`, §3, L60). -/
def toQuotZ (x : CentralProduct F m n Z hneg γ) : QuotZ m n :=
  x.idx

@[simp]
theorem toQuotZ_apply (x : CentralProduct F m n Z hneg γ) :
    toQuotZ x = x.idx := by
  rfl

theorem toQuotZ_surjective :
    Function.Surjective
      (toQuotZ (F := F) (m := m) (n := n) (Z := Z) (hneg := hneg) (γ := γ)) :=
  fun u ↦ ⟨⟨1, u⟩, rfl⟩

theorem toQuotZ_eq_iff {x y : CentralProduct F m n Z hneg γ} :
    toQuotZ x = toQuotZ y ↔ ∃ z : Z, y = centerEmbed z * x := by
  constructor
  · intro h
    refine ⟨y.coeff * x.coeff⁻¹, ?_⟩
    apply ext
    · rw [mul_coeff, centerEmbed_coeff, centerEmbed_idx, prodMulCoeff_zero_left,
        mul_one, inv_mul_cancel_right]
    · rw [mul_idx, centerEmbed_idx, xorIdx_zero_left]
      exact h.symm
  · rintro ⟨z, rfl⟩
    change x.idx = xorIdx (fun _ ↦ 0) x.idx
    rw [xorIdx_zero_left]

/-- The cardinality of `A / Z` is `2^{mn}` (`jonas18583.tex`, §3, L60, L64–66). -/
theorem card_quotZ :
    Fintype.card (QuotZ m n) = 2 ^ (m * n) := by
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul, mul_comm m n]

/-- Index-set bijection `QuotZ m n ≃ (Fin m × Fin n → ZMod 2)` underlying the group isomorphism
`quotientZMulEquivBitVec : QuotientZ ≃* Multiplicative (Fin m × Fin n → ZMod 2)`
(`jonas18583.tex`, §3, L60). -/
noncomputable def quotZEquivBitVec : QuotZ m n ≃ (Fin m × Fin n → ZMod 2) :=
  (Equiv.piCongrRight fun _ ↦ idxEquivBitVec n).trans
    (Equiv.curry (Fin m) (Fin n) (ZMod 2)).symm

/-- The surjective loop homomorphism `A →* Multiplicative (Fin m × Fin n → ZMod 2)` sending the
`k`-th generator of the `r`-th factor `D_r` to `e_{(r, k)}` with kernel `Z`
(`jonas18583.tex`, §3, L60). -/
def projBitVec :
    CentralProduct F m n Z hneg γ →* Multiplicative (Fin m × Fin n → ZMod 2) where
  toFun x := Multiplicative.ofAdd (fun p ↦ idxToBitVec (x.idx p.1) p.2)
  map_one' := by
    change Multiplicative.ofAdd (fun p : Fin m × Fin n ↦ idxToBitVec (0 : Fin (2 ^ n)) p.2) = 1
    rw [← ofAdd_zero]
    refine congrArg Multiplicative.ofAdd ?_
    funext p
    rw [idxToBitVec_zero]
    rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (fun p : Fin m × Fin n ↦ idxToBitVec (xorIdx x.idx y.idx p.1) p.2) =
      Multiplicative.ofAdd (fun p ↦ idxToBitVec (x.idx p.1) p.2) *
        Multiplicative.ofAdd (fun p ↦ idxToBitVec (y.idx p.1) p.2)
    rw [← ofAdd_add]
    refine congrArg Multiplicative.ofAdd ?_
    funext p
    exact congrFun (idxToBitVec_xor (x.idx p.1) (y.idx p.1)) p.2

theorem projBitVec_apply (x : CentralProduct F m n Z hneg γ) :
    projBitVec x = Multiplicative.ofAdd (quotZEquivBitVec x.idx) := by
  refine congrArg Multiplicative.ofAdd ?_
  funext ⟨r, k⟩
  simp [quotZEquivBitVec]

theorem projBitVec_surjective :
    Function.Surjective
      (projBitVec (F := F) (m := m) (n := n) (Z := Z) (hneg := hneg) (γ := γ)) := by
  intro v
  refine ⟨⟨1, quotZEquivBitVec.symm (Multiplicative.toAdd v)⟩, ?_⟩
  rw [projBitVec_apply]
  simp

theorem projBitVec_eq_one_iff (x : CentralProduct F m n Z hneg γ) :
    projBitVec x = 1 ↔ x ∈ centerSet := by
  constructor
  · intro hx
    have h0 : (fun p : Fin m × Fin n ↦ idxToBitVec (x.idx p.1) p.2) = 0 :=
      Multiplicative.ofAdd.injective hx
    rw [mem_centerSet_iff]
    funext r
    apply idxToBitVec_injective n
    rw [idxToBitVec_zero]
    funext k
    exact congrFun h0 (r, k)
  · intro hx
    rw [mem_centerSet_iff] at hx
    change Multiplicative.ofAdd (fun p : Fin m × Fin n ↦ idxToBitVec (x.idx p.1) p.2) = 1
    rw [← ofAdd_zero]
    refine congrArg Multiplicative.ofAdd ?_
    funext p
    rw [hx, idxToBitVec_zero]
    rfl

/-- `projBitVec` maps the `k`-th generator of the `r`-th factor `D_r` to `e_{(r, k)}`
(`jonas18583.tex`, §3, L60). -/
@[simp]
theorem projBitVec_factorEmbed_generator (r : Fin m) (k : Fin n) :
    projBitVec (factorEmbed (F := F) (m := m) (n := n) (Z := Z) (hneg := hneg) (γ := γ) r
        (CayleyDicksonLoop.generator k)) =
      Multiplicative.ofAdd (Pi.single (r, k) (1 : ZMod 2)) := by
  change Multiplicative.ofAdd
      (fun p : Fin m × Fin n ↦
        idxToBitVec (singleIdx r (CayleyDicksonLoop.generator (F := F) (n := n) (Z := Z)
          (hneg := hneg) (γ := γ r) k).idx p.1) p.2) =
    Multiplicative.ofAdd (Pi.single (r, k) (1 : ZMod 2))
  refine congrArg Multiplicative.ofAdd ?_
  have hgen : idxToBitVec (CayleyDicksonLoop.generator (F := F) (n := n) (Z := Z)
      (hneg := hneg) (γ := γ r) k).idx = Pi.single k (1 : ZMod 2) := by
    apply Multiplicative.ofAdd.injective
    rw [← CayleyDicksonLoop.projBitVec_apply]
    exact CayleyDicksonLoop.projBitVec_generator (F := F) (n := n) (Z := Z) (hneg := hneg)
      (γ := γ r) k
  funext ⟨s, j⟩
  by_cases hsr : s = r
  · subst hsr
    rw [singleIdx_same, hgen, Pi.single_apply, Pi.single_apply]
    simp
  · rw [singleIdx_of_ne _ hsr, idxToBitVec_zero, Pi.single_apply]
    simp [hsr]

/-- Equivalence relation on `A = D_1 ∗ ⋯ ∗ D_m` identifying elements in the same `Z`-coset
(`x ∼ y ↔ ∃ z : Z, y = centerEmbed z * x`, equivalently `x.idx = y.idx`). -/
def centerQuotSetoid (m n : ℕ) (Z : Subgroup Fˣ)
    (hneg : (-1 : Fˣ) ∈ Z) (γ : Fin m → Fin n → Z) :
    Setoid (CentralProduct F m n Z hneg γ) where
  r x y := x.idx = y.idx
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- The quotient `A / Z` of the central product `A = D_1 ∗ ⋯ ∗ D_m` modulo its central subgroup `Z`
(`jonas18583.tex`, §3, L60). -/
@[expose]
def QuotientZ (m n : ℕ) (Z : Subgroup Fˣ)
    (hneg : (-1 : Fˣ) ∈ Z) (γ : Fin m → Fin n → Z) : Type _ :=
  Quotient (centerQuotSetoid (F := F) m n Z hneg γ)

instance instMulQuotientZ : Mul (QuotientZ (F := F) m n Z hneg γ) where
  mul := Quotient.lift₂
    (fun x y ↦ Quotient.mk (centerQuotSetoid (F := F) m n Z hneg γ) (x * y))
    (fun x₁ y₁ x₂ y₂ hx hy ↦ by
      apply Quotient.sound
      change xorIdx x₁.idx y₁.idx = xorIdx x₂.idx y₂.idx
      have hx' : x₁.idx = x₂.idx := hx
      have hy' : y₁.idx = y₂.idx := hy
      rw [hx', hy'])

instance instOneQuotientZ : One (QuotientZ (F := F) m n Z hneg γ) :=
  ⟨Quotient.mk (centerQuotSetoid (F := F) m n Z hneg γ) 1⟩

/-- Bijection between the literal quotient `QuotientZ` (`A / Z`) and `QuotZ m n`. -/
def quotientZEquivQuotZ : QuotientZ (F := F) m n Z hneg γ ≃ QuotZ m n where
  toFun := Quotient.lift toQuotZ fun _ _ h ↦ h
  invFun u := Quotient.mk (centerQuotSetoid (F := F) m n Z hneg γ) ⟨1, u⟩
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h x =>
      exact Quotient.sound rfl
  right_inv _ := rfl

/-- Multiplicative isomorphism `A / Z ≃* Multiplicative (Fin m × Fin n → ZMod 2)` realizing
`A / Z ≅ (ℤ/2ℤ)^{mn}` (`jonas18583.tex`, §3, L60). -/
noncomputable def quotientZMulEquivBitVec :
    QuotientZ (F := F) m n Z hneg γ ≃* Multiplicative (Fin m × Fin n → ZMod 2) where
  toEquiv := quotientZEquivQuotZ.trans (quotZEquivBitVec.trans Multiplicative.ofAdd)
  map_mul' q₁ q₂ := by
    induction q₁ using Quotient.inductionOn with
    | h x =>
      induction q₂ using Quotient.inductionOn with
      | h y =>
        change Multiplicative.ofAdd (quotZEquivBitVec (x * y).idx) =
          Multiplicative.ofAdd (quotZEquivBitVec x.idx) *
            Multiplicative.ofAdd (quotZEquivBitVec y.idx)
        rw [← projBitVec_apply, ← projBitVec_apply, ← projBitVec_apply, map_mul]

/-- The support of an element `y ∈ A` in `{1, …, m}`: the set of factor indices `r : Fin m` where
`y` has a noncentral component `y.idx r ≠ 0` (`jonas18583.tex`, §3, L72–78). -/
def support (y : CentralProduct F m n Z hneg γ) : Finset (Fin m) :=
  Finset.univ.filter fun r ↦ y.idx r ≠ 0

theorem support_def (y : CentralProduct F m n Z hneg γ) :
    support y = Finset.univ.filter fun r ↦ y.idx r ≠ 0 := by
  rfl

@[simp]
theorem mem_support_iff {y : CentralProduct F m n Z hneg γ} {r : Fin m} :
    r ∈ support y ↔ y.idx r ≠ 0 := by
  simp [support]

/-- Elements from distinct factors `D_r` and `D_s` (`r ≠ s`) commute in `A = D_1 ∗ ⋯ ∗ D_m`
(`jonas18583.tex`, §3, L78). -/
theorem factorEmbed_mul_comm_of_ne {r s : Fin m} (hrs : r ≠ s)
    (a : CayleyDicksonLoop F n Z hneg (γ r)) (b : CayleyDicksonLoop F n Z hneg (γ s)) :
    factorEmbed r a * factorEmbed s b = factorEmbed s b * factorEmbed r a := by
  apply ext
  · simp only [mul_coeff, factorEmbed_coeff, factorEmbed_idx, prodMulCoeff_def]
    have hprod :
        (∏ t : Fin m, loopMulCoeff hneg (γ t) (singleIdx r a.idx t).val (singleIdx s b.idx t).val) =
          1 := by
      refine Finset.prod_eq_one fun t _ ↦ ?_
      by_cases htr : t = r
      · subst htr
        rw [singleIdx_of_ne _ hrs]
        exact loopMulCoeff_zero_right hneg (γ t) (singleIdx t a.idx t).isLt
      · rw [singleIdx_of_ne _ htr]
        exact loopMulCoeff_zero_left hneg (γ t) (singleIdx s b.idx t).isLt
    have hprod' :
        (∏ t : Fin m, loopMulCoeff hneg (γ t) (singleIdx s b.idx t).val (singleIdx r a.idx t).val) =
          1 := by
      refine Finset.prod_eq_one fun t _ ↦ ?_
      by_cases hts : t = s
      · subst hts
        rw [singleIdx_of_ne _ hrs.symm]
        exact loopMulCoeff_zero_right hneg (γ t) (singleIdx t b.idx t).isLt
      · rw [singleIdx_of_ne _ hts]
        exact loopMulCoeff_zero_left hneg (γ t) (singleIdx r a.idx t).isLt
    rw [hprod, hprod', mul_one, mul_one, mul_comm]
  · exact xorIdx_comm _ _

/-- Elements with pairwise disjoint factor supports associate in `A = D_1 ∗ ⋯ ∗ D_m`
(`jonas18583.tex`, §3, L78). -/
theorem mul_assoc_of_disjoint_support {x y z : CentralProduct F m n Z hneg γ}
    (hxy : Disjoint (support x) (support y)) (hxz : Disjoint (support x) (support z))
    (hyz : Disjoint (support y) (support z)) :
    (x * y) * z = x * (y * z) := by
  have hprod_one : ∀ a b : CentralProduct F m n Z hneg γ,
      Disjoint (support a) (support b) → prodMulCoeff hneg γ a.idx b.idx = 1 := by
    intro a b hab
    rw [prodMulCoeff_def]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    by_cases ha : a.idx r = 0
    · rw [ha]
      exact loopMulCoeff_zero_left hneg (γ r) (b.idx r).isLt
    · have hb : b.idx r = 0 := by
        by_contra hne
        exact Finset.disjoint_left.mp hab (mem_support_iff.mpr ha) (mem_support_iff.mpr hne)
      rw [hb]
      exact loopMulCoeff_zero_right hneg (γ r) (a.idx r).isLt
  have hdisj_xy_z : Disjoint (support (x * y)) (support z) := by
    rw [Finset.disjoint_left]
    intro r hrxy hrz
    rw [mem_support_iff] at hrxy hrz
    have hx0 : x.idx r = 0 := by
      by_contra hne
      exact Finset.disjoint_left.mp hxz (mem_support_iff.mpr hne) (mem_support_iff.mpr hrz)
    have hy0 : y.idx r = 0 := by
      by_contra hne
      exact Finset.disjoint_left.mp hyz (mem_support_iff.mpr hne) (mem_support_iff.mpr hrz)
    apply hrxy
    apply Fin.ext
    simp [mul_idx, xorIdx_apply_val, hx0, hy0]
  have hdisj_x_yz : Disjoint (support x) (support (y * z)) := by
    rw [Finset.disjoint_left]
    intro r hrx hryz
    rw [mem_support_iff] at hrx hryz
    have hy0 : y.idx r = 0 := by
      by_contra hne
      exact Finset.disjoint_left.mp hxy (mem_support_iff.mpr hrx) (mem_support_iff.mpr hne)
    have hz0 : z.idx r = 0 := by
      by_contra hne
      exact Finset.disjoint_left.mp hxz (mem_support_iff.mpr hrx) (mem_support_iff.mpr hne)
    apply hryz
    apply Fin.ext
    simp [mul_idx, xorIdx_apply_val, hy0, hz0]
  have h1 : prodMulCoeff hneg γ (xorIdx x.idx y.idx) z.idx = 1 :=
    hprod_one (x * y) z hdisj_xy_z
  have h2 : prodMulCoeff hneg γ x.idx (xorIdx y.idx z.idx) = 1 :=
    hprod_one x (y * z) hdisj_x_yz
  apply ext
  · simp only [mul_coeff, mul_idx, hprod_one x y hxy, hprod_one y z hyz, h1, h2, mul_one, mul_assoc]
  · funext r
    apply Fin.ext
    simp only [mul_idx, xorIdx_apply_val]
    exact Nat.xor_assoc (x.idx r).val (y.idx r).val (z.idx r).val

/-- The rank `rank_A(y)` of an element `y ∈ A = D_1 ∗ ⋯ ∗ D_m`, defined as the number `k` of
factors `D_{i_1}, …, D_{i_k}` (`i_1 < i_2 < ⋯ < i_k`) in which `y` has noncentral components
`x_{i_j} ∈ D_{i_j} \ Z` (`jonas18583.tex`, §3, L72–78). -/
def rank (y : CentralProduct F m n Z hneg γ) : ℕ :=
  (support y).card

theorem rank_eq_card_support (y : CentralProduct F m n Z hneg γ) :
    rank y = (support y).card := by
  rfl

theorem rank_def (y : CentralProduct F m n Z hneg γ) :
    rank y = (Finset.univ.filter fun r : Fin m ↦ y.idx r ≠ 0).card := by
  rfl

theorem rank_le (y : CentralProduct F m n Z hneg γ) :
    rank y ≤ m := by
  simpa [rank, support] using Finset.card_filter_le (Finset.univ : Finset (Fin m))
    (fun r : Fin m ↦ y.idx r ≠ 0)

/-- `rank_A(y) = 0` if and only if `y ∈ Z` (`jonas18583.tex`, §3, L78). -/
@[simp]
theorem rank_eq_zero_iff {y : CentralProduct F m n Z hneg γ} :
    rank y = 0 ↔ y ∈ centerSet := by
  rw [rank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff, mem_centerSet_iff]
  simp [funext_iff]

/-- `rank_A(y) = 1` if and only if `y ∈ D_k \ Z` for some `k ∈ {1, …, m}`
(`jonas18583.tex`, §3, L72–78, L150). -/
theorem rank_eq_one_iff {y : CentralProduct F m n Z hneg γ} :
    rank y = 1 ↔ ∃ k : Fin m, y ∈ factorSet k \ centerSet := by
  rw [rank, Finset.card_eq_one]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [mem_factorSet_sdiff_centerSet_iff]
    have hmem : ∀ r : Fin m, y.idx r ≠ 0 ↔ r = k := by
      intro r
      rw [← mem_support_iff, hk, Finset.mem_singleton]
    refine ⟨(hmem k).mpr rfl, fun r hr ↦ by_contra fun hne ↦ hr ((hmem r).mp hne)⟩
  · rintro ⟨k, hk⟩
    rw [mem_factorSet_sdiff_centerSet_iff] at hk
    refine ⟨k, Finset.ext fun r ↦ ?_⟩
    rw [mem_support_iff, Finset.mem_singleton]
    constructor
    · intro hne
      by_contra hrk
      exact hne (hk.2 r hrk)
    · rintro rfl
      exact hk.1

/-- Right-associated product of a list of elements in `CentralProduct F m n Z hneg γ`. -/
def listMul : List (CentralProduct F m n Z hneg γ) → CentralProduct F m n Z hneg γ
  | [] => 1
  | a :: l => a * listMul l

private lemma listMul_idx_ne_zero_iff_and_coeff
    (l : List (CentralProduct F m n Z hneg γ))
    (ιl : List (Fin m)) (hlen : l.length = ιl.length) (hnodup : ιl.Nodup)
    (hmem : ∀ j : Fin l.length, l[j] ∈ factorSet (ιl[j]'(by omega)) \ centerSet) :
    (∀ r : Fin m, (listMul l).idx r ≠ 0 ↔ r ∈ ιl) ∧
      (listMul l).coeff = (l.map coeff).prod := by
  induction l generalizing ιl with
  | nil =>
    cases ιl with
    | nil =>
      exact ⟨fun r ↦ by simp [listMul], rfl⟩
    | cons _ _ => simp at hlen
  | cons a t ih =>
    cases ιl with
    | nil => simp at hlen
    | cons r₀ tr =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.nodup_cons] at hnodup
      have ha : a ∈ factorSet r₀ \ centerSet := by
        simpa using hmem ⟨0, by simp⟩
      have ha_iff := (mem_factorSet_sdiff_centerSet_iff r₀).mp ha
      have ht := ih tr hlen hnodup.2 fun j ↦ by
        simpa using hmem ⟨j.val + 1, by simp [j.isLt]⟩
      have hdisj : prodMulCoeff hneg γ a.idx (listMul t).idx = 1 := by
        rw [prodMulCoeff_def]
        refine Finset.prod_eq_one fun r _ ↦ ?_
        by_cases hrr₀ : r = r₀
        · subst hrr₀
          have ht0 : (listMul t).idx r = 0 := by
            by_contra hne
            exact hnodup.1 ((ht.1 r).mp hne)
          rw [ht0]
          exact loopMulCoeff_zero_right hneg (γ r) (a.idx r).isLt
        · rw [ha_iff.2 r hrr₀]
          exact loopMulCoeff_zero_left hneg (γ r) ((listMul t).idx r).isLt
      refine ⟨fun r ↦ ?_, ?_⟩
      · rw [listMul, mul_idx, List.mem_cons]
        by_cases hrr₀ : r = r₀
        · subst hrr₀
          have ht0 : (listMul t).idx r = 0 := by
            by_contra hne
            exact hnodup.1 ((ht.1 r).mp hne)
          have hxor : xorIdx a.idx (listMul t).idx r = a.idx r := by
            apply Fin.ext
            simp [xorIdx_apply_val, ht0]
          rw [hxor]
          exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ha_iff.1⟩
        · have hxor : xorIdx a.idx (listMul t).idx r = (listMul t).idx r := by
            apply Fin.ext
            simp [xorIdx_apply_val, ha_iff.2 r hrr₀]
          rw [hxor, ht.1 r]
          exact ⟨Or.inr, fun h ↦ h.resolve_left hrr₀⟩
      · simp only [listMul, mul_coeff, hdisj, mul_one, List.map_cons, List.prod_cons, ht.2]

/-- Well-definedness of element rank (`jonas18583.tex`, §3, L78): if `y = x_{i_1} ⋯ x_{i_k}`
with `x_{i_j} ∈ D_{i_j} \ Z` from pairwise distinct factors (in any order, without requiring
`i_1 < ⋯ < i_k`), then `rank_A(y) = k`. All associators and commutators among elements of
distinct factors vanish by `factorEmbed_mul_comm_of_ne` and `mul_assoc_of_disjoint_support`. -/
theorem rank_unique_of_prod {y : CentralProduct F m n Z hneg γ} {k : ℕ}
    (ι : Fin k → Fin m) (hι : Function.Injective ι)
    (x : Fin k → CentralProduct F m n Z hneg γ)
    (hx : ∀ j : Fin k, x j ∈ factorSet (ι j) \ centerSet)
    (hy : y = listMul (List.ofFn x)) : rank y = k := by
  subst hy
  have hnodup : (List.ofFn ι).Nodup := List.nodup_ofFn.mpr hι
  have hprop := listMul_idx_ne_zero_iff_and_coeff (List.ofFn x) (List.ofFn ι)
    (by simp) hnodup fun j ↦ by
      have hj : j.val < k := by simpa using j.isLt
      simpa [List.getElem_ofFn] using hx ⟨j.val, hj⟩
  have hsupp : support (listMul (List.ofFn x)) = Finset.univ.image ι := by
    ext r
    rw [mem_support_iff, hprop.1 r, List.mem_ofFn, Finset.mem_image]
    simp
  rw [rank_eq_card_support, hsupp, Finset.card_image_of_injective _ hι,
    Finset.card_univ, Fintype.card_fin]

/-- Factorization characterization of rank (`jonas18583.tex`, §3, L72–78): for `k ≥ 1`,
`rank_A(y) = k` if and only if `y = x_{i_1} ⋯ x_{i_k}` for some strictly increasing sequence
`i_1 < ⋯ < i_k` and elements `x_{i_j} ∈ D_{i_j} \ Z`. -/
theorem rank_eq_iff_exists_strictMono_prod {y : CentralProduct F m n Z hneg γ} {k : ℕ}
    (hk : 0 < k) :
    rank y = k ↔
      ∃ (ι : Fin k → Fin m) (x : Fin k → CentralProduct F m n Z hneg γ),
        StrictMono ι ∧
          (∀ j : Fin k, x j ∈ factorSet (ι j) \ centerSet) ∧
          y = listMul (List.ofFn x) := by
  constructor
  · intro hrk
    let e := (support y).orderIsoOfFin hrk
    let ι : Fin k → Fin m := fun j ↦ (e j).val
    have hι : StrictMono ι := fun a b hab ↦ e.strictMono hab
    let x : Fin k → CentralProduct F m n Z hneg γ := fun j ↦
      factorEmbed (ι j) ⟨if j.val = 0 then y.coeff else 1, y.idx (ι j)⟩
    have hx : ∀ j : Fin k, x j ∈ factorSet (ι j) \ centerSet := by
      intro j
      rw [mem_factorSet_sdiff_centerSet_iff]
      refine ⟨?_, fun r hr ↦ by simp [x, hr]⟩
      simpa [x] using mem_support_iff.mp (e j).property
    refine ⟨ι, x, hι, hx, ?_⟩
    have hnodup : (List.ofFn ι).Nodup :=
      List.nodup_ofFn.mpr hι.injective
    have hprop := listMul_idx_ne_zero_iff_and_coeff (List.ofFn x) (List.ofFn ι)
      (by simp) hnodup fun j ↦ by
        have hj : j.val < k := by simpa using j.isLt
        simpa [List.getElem_ofFn] using hx ⟨j.val, hj⟩
    have hidx_eq : ∀ r : Fin m, (listMul (List.ofFn x)).idx r = y.idx r := by
      have haux : ∀ (l : List (CentralProduct F m n Z hneg γ))
          (ιl : List (Fin m)) (_ : l.length = ιl.length)
          (_ : ιl.Nodup)
          (_ : ∀ (j : Fin l.length),
            l[j].idx = singleIdx (ιl[j]'(by omega)) (y.idx (ιl[j]'(by omega)))),
          ∀ r : Fin m, (listMul l).idx r = if r ∈ ιl then y.idx r else 0 := by
        intro l
        induction l with
        | nil =>
          intro ιl hlen _ _ r
          cases ιl with
          | nil => simp [listMul]
          | cons _ _ => simp at hlen
        | cons a t ih =>
          intro ιl hlen hnodup hmem r
          cases ιl with
          | nil => simp at hlen
          | cons r₀ tr =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            rw [List.nodup_cons] at hnodup
            have ha0 : a.idx = singleIdx r₀ (y.idx r₀) := by
              simpa using hmem ⟨0, by simp⟩
            have ht0 := ih tr hlen hnodup.2 (fun j ↦ by
              simpa using hmem ⟨j.val + 1, by simp [j.isLt]⟩) r
            simp only [listMul, mul_idx, List.mem_cons]
            by_cases hrr₀ : r = r₀
            · subst hrr₀
              simp only [true_or, ↓reduceIte]
              apply Fin.ext
              simp [xorIdx_apply_val, ha0, ht0, hnodup.1]
            · simp only [hrr₀, false_or]
              apply Fin.ext
              simp [xorIdx_apply_val, ha0, ht0, hrr₀]
      intro r
      have hr := haux (List.ofFn x) (List.ofFn ι) (by simp) hnodup (fun j ↦ by
        have hj : j.val < k := by simpa using j.isLt
        simp [List.getElem_ofFn, x]) r
      rw [hr]
      by_cases hmem_supp : r ∈ support y
      · have hmem_list : r ∈ List.ofFn ι := by
          rw [List.mem_ofFn]
          exact ⟨e.symm ⟨r, hmem_supp⟩, by simp [ι]⟩
        simp [hmem_list]
      · have hnot_list : r ∉ List.ofFn ι := by
          rw [List.mem_ofFn]
          rintro ⟨j, rfl⟩
          exact hmem_supp (e j).property
        simp only [hnot_list, ↓reduceIte]
        by_contra hne
        exact hmem_supp (mem_support_iff.mpr (Ne.symm hne))
    have hcoeff_eq : (listMul (List.ofFn x)).coeff = y.coeff := by
      rw [hprop.2, List.map_ofFn, List.prod_ofFn]
      have h0 : (⟨0, hk⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
      rw [Finset.prod_eq_single ⟨0, hk⟩]
      · simp [x]
      · intro j _ hj0
        have hjval : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        simp [x, hjval]
      · intro h
        exact absurd h0 h
    exact ext hcoeff_eq.symm (funext fun r ↦ (hidx_eq r).symm)
  · rintro ⟨ι, x, hι, hx, hy⟩
    exact rank_unique_of_prod ι hι.injective x hx hy

end CentralProduct

end Papers.arxiv_2603_20495
