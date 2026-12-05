module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pubali Sengupta, Amartya Goswami, Pronay
   Biswas, Sujit Kumar Sardar, "On the Subtractive Ideal Structure of Commutative Semirings",
   arXiv:2601.02120 (v2), https://arxiv.org/abs/2601.02120. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02120.Quotients

/-!
# Congruences and Saturated Ideals in Additively Idempotent Semirings

Formalization of Section 6.1 (`Additively idempotent semirings`, `paper.tex:993-1118`) of
Sengupta, Goswami, Biswas, and Sardar, *On the Subtractive Ideal Structure of Commutative
Semirings* (`arXiv:2601.02120` (v2)), over standard Lean axioms.

## Main declarations

* `IsPrimeCongruence`, `IsKPrimeCongruence`: prime and `k`-prime congruences (Def. 6.18,
  Rem. 6.20).
* `excellentCon`, `satClosure`, `IsSaturated`, `IsExcellentCongruence`,
  `IsExcellentIrreducibleCongruence`: Lescot's excellent congruences and saturated ideals
  (Def. 6.19).
* `isSubtractive_satClosure`, `satClosure_eq_subtractiveClosure`,
  `isSaturated_iff_isSubtractive`, `excellentCon_satClosure`: saturated closure coincides with
  `k`-closure in additively idempotent semirings (Lemma 6.21, Thm. 6.22).
* `IsKMaximalCongruence`, `IsKMaximalCongruence.isKPrimeCongruence`,
  `isKMaximalCongruence_bourneCon_iff`, `IsKPrimeCongruence.isKIrreducibleCongruence`,
  `IsKIrreducible.isKIrreducibleCongruence`,
  `isExcellentIrreducibleCongruence_of_isKIrreducible_satClosure`: congruence hierarchy
  (Def. 6.23, Thms. 6.24–6.28).
* `IsAbsolutelyPrime`, `IsAbsolutelyKPrime`, `IsAbsolutelyKPrime.isKPrime`,
  `exists_idemCommSemiring_isKMaximal_not_isAbsolutelyKPrime`,
  `isAbsolutelyKPrime_of_unit_mod_excellentCon`,
  `IsKMaximal.isAbsolutelyKPrime_of_add_one_eq_one`,
  `IsKMaximal.isAbsolutelyKPrime_boundedDistribLatticeSemiring`: absolutely `k`-prime ideals
  (Def. 6.29, Thm. 6.30), together with the counterexample (`Zoi3`) and sufficient conditions
  (`x + 1 = 1` and bounded distributive lattices) underlying the removal in `v2` of `v1`
  Theorem 6.31 ("every `k`-maximal ideal is absolutely `k`-prime", replaced by a commented
  remark at `paper.tex:1116-1118` noting that Lescot's zero-divisor prime congruence is weaker
  than Joó–Mincheva's prime congruence).
-/

public section

namespace Papers.arxiv_2601_02120

/-! ### Section 6.1.1: Prime Congruences, Excellent Congruences, and Saturated Closure -/

section CongruenceDefinitions

variable {S : Type*} [CommSemiring S]

/-- Definition 6.18 (`paper.tex:995-997`): a ring congruence `ρ` on `S` is *prime* if `ρ ≠ ⊤` and
`ρ (a * b) 0` implies `ρ a 0` or `ρ b 0` for all `a, b : S`. -/
def IsPrimeCongruence (ρ : RingCon S) : Prop :=
  ρ ≠ ⊤ ∧ ∀ ⦃a b : S⦄, ρ (a * b) 0 → ρ a 0 ∨ ρ b 0

theorem isPrimeCongruence_def (ρ : RingCon S) :
    IsPrimeCongruence ρ = (ρ ≠ ⊤ ∧ ∀ ⦃a b : S⦄, ρ (a * b) 0 → ρ a 0 ∨ ρ b 0) :=
  (rfl)

@[simp, grind =]
theorem isPrimeCongruence_iff {ρ : RingCon S} :
    IsPrimeCongruence ρ ↔ ρ ≠ ⊤ ∧ ∀ ⦃a b : S⦄, ρ (a * b) 0 → ρ a 0 ∨ ρ b 0 :=
  Iff.rfl

/-- Remark 6.20 (`paper.tex:1005-1007`): a congruence `ρ` on `S` is `k`-prime if it is both a
`k`-congruence and a prime congruence. -/
def IsKPrimeCongruence (ρ : RingCon S) : Prop :=
  IsKCongruence ρ ∧ IsPrimeCongruence ρ

theorem isKPrimeCongruence_def (ρ : RingCon S) :
    IsKPrimeCongruence ρ = (IsKCongruence ρ ∧ IsPrimeCongruence ρ) :=
  (rfl)

@[simp, grind =]
theorem isKPrimeCongruence_iff {ρ : RingCon S} :
    IsKPrimeCongruence ρ ↔ IsKCongruence ρ ∧ IsPrimeCongruence ρ :=
  Iff.rfl

@[simp]
theorem zeroClassIdeal_eq_top_iff {ρ : RingCon S} :
    zeroClassIdeal ρ = ⊤ ↔ ρ = ⊤ := by
  rw [Ideal.eq_top_iff_one, mem_zeroClassIdeal_iff]
  refine ⟨fun h1 ↦ RingCon.ext fun x y ↦ ?_, fun htop ↦ htop ▸ trivial⟩
  have hzero : ∀ z : S, ρ z 0 := fun z ↦ by
    have hz := ρ.mul (ρ.refl z) h1
    simpa only [mul_one, mul_zero] using hz
  simp only [RingCon.coe_top, Pi.top_apply, Prop.top_eq_true, iff_true]
  exact ρ.trans (hzero x) (ρ.symm (hzero y))

@[simp]
theorem zeroClassIdeal_inf (ρ₁ ρ₂ : RingCon S) :
    zeroClassIdeal (ρ₁ ⊓ ρ₂) = zeroClassIdeal ρ₁ ⊓ zeroClassIdeal ρ₂ := by
  ext x
  simp [RingCon.inf_iff_and]

theorem IsKCongruence.eq_bourneCon_zeroClassIdeal {ρ : RingCon S} (hρ : IsKCongruence ρ) :
    ρ = (zeroClassIdeal ρ).bourneCon := by
  obtain ⟨A, rfl⟩ := isKCongruence_iff.mp hρ
  rw [zeroClassIdeal_bourneCon, Ideal.subtractiveClosure_bourneCon]

theorem isPrimeCongruence_iff_isPrime_zeroClassIdeal {ρ : RingCon S} :
    IsPrimeCongruence ρ ↔ (zeroClassIdeal ρ).IsPrime := by
  simp only [isPrimeCongruence_iff, Ideal.isPrime_iff, ne_eq, zeroClassIdeal_eq_top_iff,
    mem_zeroClassIdeal_iff]

theorem isKPrimeCongruence_bourneCon_iff {I : Ideal S} [I.IsSubtractive] :
    IsKPrimeCongruence I.bourneCon ↔ IsKPrime I := by
  rw [isKPrimeCongruence_iff, isPrimeCongruence_iff_isPrime_zeroClassIdeal,
    zeroClassIdeal_bourneCon, Ideal.subtractiveClosure_eq_self, isKPrime_iff]
  exact ⟨fun ⟨_, hp⟩ ↦ ⟨inferInstance, hp⟩, fun ⟨_, hp⟩ ↦ ⟨isKCongruence_bourneCon I, hp⟩⟩

/-- Definition 6.19 (`paper.tex:1001-1003`): Lescot's *excellent congruence* `ρ_I` associated
with an ideal `I` of `S`, relating `a`
and `b` when `a + z = b + z` for some `z ∈ I`. -/
def excellentCon (I : Ideal S) : RingCon S where
  r a b := ∃ z ∈ I, a + z = b + z
  iseqv :=
    { refl a := ⟨0, I.zero_mem, rfl⟩
      symm := fun ⟨z, hz, h⟩ ↦ ⟨z, hz, h.symm⟩
      trans := by
        rintro a b c ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩
        refine ⟨z₁ + z₂, I.add_mem hz₁ hz₂, ?_⟩
        calc a + (z₁ + z₂) = (a + z₁) + z₂ := (add_assoc _ _ _).symm
          _ = (b + z₂) + z₁ := by rw [h₁]; ac_rfl
          _ = c + (z₁ + z₂) := by rw [h₂]; ac_rfl }
  add' := by
    rintro a₁ b₁ a₂ b₂ ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩
    exact ⟨z₁ + z₂, I.add_mem hz₁ hz₂, by
      rw [add_add_add_comm, h₁, h₂, add_add_add_comm]⟩
  mul' := by
    rintro a₁ b₁ a₂ b₂ ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩
    refine ⟨z₁ * a₂ + b₁ * z₂,
      I.add_mem (I.mul_mem_right a₂ hz₁) (I.mul_mem_left b₁ hz₂), ?_⟩
    calc a₁ * a₂ + (z₁ * a₂ + b₁ * z₂) = (a₁ + z₁) * a₂ + b₁ * z₂ := by ring
      _ = b₁ * (a₂ + z₂) + z₁ * a₂ := by rw [h₁]; ring
      _ = b₁ * b₂ + (z₁ * a₂ + b₁ * z₂) := by rw [h₂]; ring

theorem excellentCon_def (I : Ideal S) :
    ⇑(excellentCon I) = fun a b ↦ ∃ z ∈ I, a + z = b + z :=
  (rfl)

@[simp, grind =]
theorem excellentCon_rel_iff {I : Ideal S} {a b : S} :
    excellentCon I a b ↔ ∃ z ∈ I, a + z = b + z :=
  Iff.rfl

@[gcongr, mono]
theorem excellentCon_mono {I J : Ideal S} (hIJ : I ≤ J) :
    excellentCon I ≤ excellentCon J :=
  fun _ _ ⟨z, hz, h⟩ ↦ ⟨z, hIJ hz, h⟩

theorem excellentCon_le_bourneCon (I : Ideal S) :
    excellentCon I ≤ I.bourneCon :=
  fun _ _ ⟨z, hz, h⟩ ↦ Ideal.bourneCon_rel_iff.mpr ⟨z, hz, z, hz, h⟩

/-- Definition 6.19 (`paper.tex:1001-1003`): the *saturated closure* `satClosure I` (`\bar{I}`) of
an ideal `I` of `S`, with carrier `{x : S | ∃ z ∈ I, x + z = z}`. -/
def satClosure (I : Ideal S) : Ideal S where
  carrier := {x : S | ∃ z ∈ I, x + z = z}
  zero_mem' := ⟨0, I.zero_mem, zero_add 0⟩
  add_mem' := by
    rintro x y ⟨z₁, hz₁, hx⟩ ⟨z₂, hz₂, hy⟩
    refine ⟨z₁ + z₂, I.add_mem hz₁ hz₂, ?_⟩
    calc (x + y) + (z₁ + z₂)
        = (x + z₁) + (y + z₂) := add_add_add_comm x y z₁ z₂
      _ = z₁ + z₂ := by rw [hx, hy]
  smul_mem' := by
    rintro r x ⟨z, hz, hx⟩
    refine ⟨r * z, I.mul_mem_left r hz, ?_⟩
    change r * x + r * z = r * z
    rw [← mul_add, hx]

theorem satClosure_def (I : Ideal S) :
    (satClosure I : Set S) = {x : S | ∃ z ∈ I, x + z = z} :=
  (rfl)

@[simp, grind =]
theorem mem_satClosure_iff {I : Ideal S} {x : S} :
    x ∈ satClosure I ↔ ∃ z ∈ I, x + z = z :=
  Iff.rfl

@[gcongr, mono]
theorem satClosure_mono {I J : Ideal S} (hIJ : I ≤ J) :
    satClosure I ≤ satClosure J :=
  fun _ ⟨z, hz, h⟩ ↦ ⟨z, hIJ hz, h⟩

@[simp]
theorem zeroClassIdeal_excellentCon (I : Ideal S) :
    zeroClassIdeal (excellentCon I) = satClosure I := by
  ext x
  simp [zero_add]

theorem satClosure_le_subtractiveClosure (I : Ideal S) :
    satClosure I ≤ I.subtractiveClosure := by
  intro x hx
  obtain ⟨z, hz, hxz⟩ := mem_satClosure_iff.mp hx
  exact Ideal.mem_subtractiveClosure_iff.mpr ⟨z, hz, hxz.symm ▸ hz⟩

/-- Definition 6.19 (`paper.tex:1001-1003`): an ideal `I` is *saturated* if
`I = satClosure I`. -/
def IsSaturated (I : Ideal S) : Prop :=
  I = satClosure I

theorem isSaturated_def (I : Ideal S) :
    IsSaturated I = (I = satClosure I) :=
  (rfl)

@[simp, grind =]
theorem isSaturated_iff {I : Ideal S} :
    IsSaturated I ↔ I = satClosure I :=
  Iff.rfl

/-- Definition 6.19 (`paper.tex:1001-1003`): a congruence `ρ` on `S` is *excellent* if
`ρ = excellentCon J` for some ideal `J` of `S`. -/
def IsExcellentCongruence (ρ : RingCon S) : Prop :=
  ∃ J : Ideal S, ρ = excellentCon J

theorem isExcellentCongruence_def (ρ : RingCon S) :
    IsExcellentCongruence ρ = ∃ J : Ideal S, ρ = excellentCon J :=
  (rfl)

@[simp, grind =]
theorem isExcellentCongruence_iff {ρ : RingCon S} :
    IsExcellentCongruence ρ ↔ ∃ J : Ideal S, ρ = excellentCon J :=
  Iff.rfl

theorem isExcellentCongruence_excellentCon (J : Ideal S) :
    IsExcellentCongruence (excellentCon J) :=
  ⟨J, rfl⟩

/-- An excellent congruence `θ` is *excellent-irreducible* (`paper.tex:1090-1095`) if `θ ≠ ⊤`
and `ρ₁ ⊓ ρ₂ = θ` implies `ρ₁ = θ` or `ρ₂ = θ` for all excellent congruences `ρ₁, ρ₂`. -/
def IsExcellentIrreducibleCongruence (θ : RingCon S) : Prop :=
  IsExcellentCongruence θ ∧ θ ≠ ⊤ ∧
    ∀ ⦃ρ₁ ρ₂ : RingCon S⦄, IsExcellentCongruence ρ₁ → IsExcellentCongruence ρ₂ →
      ρ₁ ⊓ ρ₂ = θ → ρ₁ = θ ∨ ρ₂ = θ

theorem isExcellentIrreducibleCongruence_def (θ : RingCon S) :
    IsExcellentIrreducibleCongruence θ = (IsExcellentCongruence θ ∧ θ ≠ ⊤ ∧
      ∀ ⦃ρ₁ ρ₂ : RingCon S⦄, IsExcellentCongruence ρ₁ → IsExcellentCongruence ρ₂ →
        ρ₁ ⊓ ρ₂ = θ → ρ₁ = θ ∨ ρ₂ = θ) :=
  (rfl)

@[simp, grind =]
theorem isExcellentIrreducibleCongruence_iff {θ : RingCon S} :
    IsExcellentIrreducibleCongruence θ ↔ IsExcellentCongruence θ ∧ θ ≠ ⊤ ∧
      ∀ ⦃ρ₁ ρ₂ : RingCon S⦄, IsExcellentCongruence ρ₁ → IsExcellentCongruence ρ₂ →
        ρ₁ ⊓ ρ₂ = θ → ρ₁ = θ ∨ ρ₂ = θ :=
  Iff.rfl

/-- Definition 6.23 (`paper.tex:1031-1033`): a `k`-congruence `θ` is `k`-maximal if `θ ≠ ⊤` and
`θ ≤ ρ` implies `ρ = θ` or `ρ = ⊤` for every `k`-congruence `ρ` on `S`. -/
def IsKMaximalCongruence (θ : RingCon S) : Prop :=
  IsKCongruence θ ∧ θ ≠ ⊤ ∧
    ∀ ⦃ρ : RingCon S⦄, IsKCongruence ρ → θ ≤ ρ → ρ = θ ∨ ρ = ⊤

theorem isKMaximalCongruence_def (θ : RingCon S) :
    IsKMaximalCongruence θ = (IsKCongruence θ ∧ θ ≠ ⊤ ∧
      ∀ ⦃ρ : RingCon S⦄, IsKCongruence ρ → θ ≤ ρ → ρ = θ ∨ ρ = ⊤) :=
  (rfl)

@[simp, grind =]
theorem isKMaximalCongruence_iff {θ : RingCon S} :
    IsKMaximalCongruence θ ↔ IsKCongruence θ ∧ θ ≠ ⊤ ∧
      ∀ ⦃ρ : RingCon S⦄, IsKCongruence ρ → θ ≤ ρ → ρ = θ ∨ ρ = ⊤ :=
  Iff.rfl

/-- Definition 6.29 (`paper.tex:1103-1106`): a proper ideal `I` of `S` is *absolutely prime* if
`excellentCon I (a * b) (a * c)` implies `a ∈ satClosure I` or `excellentCon I b c`. -/
def IsAbsolutelyPrime (I : Ideal S) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃a b c : S⦄, excellentCon I (a * b) (a * c) →
    a ∈ satClosure I ∨ excellentCon I b c

theorem isAbsolutelyPrime_def (I : Ideal S) :
    IsAbsolutelyPrime I = (I ≠ ⊤ ∧ ∀ ⦃a b c : S⦄, excellentCon I (a * b) (a * c) →
      a ∈ satClosure I ∨ excellentCon I b c) :=
  (rfl)

@[simp, grind =]
theorem isAbsolutelyPrime_iff {I : Ideal S} :
    IsAbsolutelyPrime I ↔ I ≠ ⊤ ∧ ∀ ⦃a b c : S⦄, excellentCon I (a * b) (a * c) →
      a ∈ satClosure I ∨ excellentCon I b c :=
  Iff.rfl

/-- Definition 6.29 (`paper.tex:1103-1106`): an ideal `I` of `S` is *absolutely `k`-prime* if
it is both subtractive and absolutely prime. -/
def IsAbsolutelyKPrime (I : Ideal S) : Prop :=
  I.IsSubtractive ∧ IsAbsolutelyPrime I

theorem isAbsolutelyKPrime_def (I : Ideal S) :
    IsAbsolutelyKPrime I = (I.IsSubtractive ∧ IsAbsolutelyPrime I) :=
  (rfl)

@[simp, grind =]
theorem isAbsolutelyKPrime_iff {I : Ideal S} :
    IsAbsolutelyKPrime I ↔ I.IsSubtractive ∧ IsAbsolutelyPrime I :=
  Iff.rfl

end CongruenceDefinitions

/-! ### Section 6.1.2: Saturated Ideals and `k`-Ideals (Lemma 6.21 & Theorem 6.22) -/

section SaturatedAndSubtractive

/-- For any ideal `I` of a commutative semiring, `satClosure I` is subtractive (realized as the
zero congruence class `zeroClassIdeal (excellentCon I)`). -/
instance instIsSubtractiveSatClosure {S : Type*} [CommSemiring S] (I : Ideal S) :
    (satClosure I).IsSubtractive := by
  rw [← zeroClassIdeal_excellentCon I]
  infer_instance

/-- Lemma 6.21 (`paper.tex:1011-1013`): in an additively idempotent commutative
semiring `S`, the saturated closure `satClosure I` of any ideal `I` is a subtractive ideal. -/
theorem isSubtractive_satClosure {S : Type*} [IdemCommSemiring S] (I : Ideal S) :
    (satClosure I).IsSubtractive :=
  instIsSubtractiveSatClosure I

section Idempotent

variable {S : Type*} [IdemCommSemiring S]

theorem le_satClosure (I : Ideal S) : I ≤ satClosure I :=
  fun x hx ↦ ⟨x, hx, add_idem x⟩

/-- Theorem 6.22 (`paper.tex:1023-1025`): in an additively idempotent commutative semiring, the
saturated closure `satClosure I` coincides with the subtractive closure `I.subtractiveClosure`. -/
theorem satClosure_eq_subtractiveClosure (I : Ideal S) :
    satClosure I = I.subtractiveClosure := by
  refine le_antisymm (satClosure_le_subtractiveClosure I) fun x hx ↦ ?_
  obtain ⟨y, hy, hxy⟩ := Ideal.mem_subtractiveClosure_iff.mp hx
  refine mem_satClosure_iff.mpr ⟨(x + y) + y, I.add_mem hxy hy, ?_⟩
  calc x + ((x + y) + y)
      = ((x + x) + y) + y := by ac_rfl
    _ = (x + y) + y := by rw [add_idem x]

/-- Theorem 6.22 (`paper.tex:1023-1025`): in an additively
idempotent commutative semiring, an ideal `I` is saturated if and only if it is subtractive. -/
theorem isSaturated_iff_isSubtractive (I : Ideal S) :
    IsSaturated I ↔ I.IsSubtractive := by
  rw [isSaturated_iff, satClosure_eq_subtractiveClosure, eq_comm,
    Ideal.subtractiveClosure_eq_self_iff]

/-- In an additively idempotent commutative semiring, `excellentCon I` and `I.bourneCon`
coincide for every ideal `I`. -/
theorem excellentCon_eq_bourneCon (I : Ideal S) :
    excellentCon I = I.bourneCon := by
  refine le_antisymm (excellentCon_le_bourneCon I) fun a b hab ↦ ?_
  obtain ⟨u, hu, v, hv, hab⟩ := Ideal.bourneCon_rel_iff.mp hab
  refine excellentCon_rel_iff.mpr ⟨u + v, I.add_mem hu hv, ?_⟩
  calc a + (u + v)
      = (a + u) + v := (add_assoc a u v).symm
    _ = (b + v) + v := by rw [hab]
    _ = b + (v + v) := add_assoc b v v
    _ = b + v := by rw [add_idem v]
    _ = a + u := hab.symm
    _ = a + (u + u) := by rw [add_idem u]
    _ = (a + u) + u := (add_assoc a u u).symm
    _ = (b + v) + u := by rw [hab]
    _ = b + (u + v) := by ac_rfl

@[simp]
theorem excellentCon_satClosure (J : Ideal S) :
    excellentCon (satClosure J) = excellentCon J := by
  rw [excellentCon_eq_bourneCon, satClosure_eq_subtractiveClosure,
    Ideal.subtractiveClosure_bourneCon, ← excellentCon_eq_bourneCon]

end Idempotent

end SaturatedAndSubtractive

/-! ### Section 6.1.3: `k`-Maximal, `k`-Prime, and Irreducible Congruences (Theorems 6.24–6.28) -/

section CongruenceRelations

section GeneralSemiring

variable {S : Type*} [CommSemiring S]

/-- Theorem 6.24 (`paper.tex:1035-1037`): in any commutative semiring `S`, every `k`-maximal
congruence is a `k`-prime congruence. -/
theorem IsKMaximalCongruence.isKPrimeCongruence {θ : RingCon S}
    (hθ : IsKMaximalCongruence θ) : IsKPrimeCongruence θ := by
  obtain ⟨hK, hne, hmax⟩ := isKMaximalCongruence_iff.mp hθ
  refine isKPrimeCongruence_iff.mpr ⟨hK, isPrimeCongruence_iff.mpr ⟨hne, fun {u v} huv ↦ ?_⟩⟩
  by_cases hu : θ u 0
  · exact Or.inl hu
  · right
    obtain ⟨A, rfl⟩ := isKCongruence_iff.mp hK
    let B : Ideal S := Ideal.span ({u} : Set S) ⊔ A
    have hAB : A.bourneCon ≤ B.bourneCon := Ideal.bourneCon_mono le_sup_right
    rcases hmax (isKCongruence_bourneCon B) hAB with hBA | hBtop
    · exfalso
      have huB : B.bourneCon u 0 :=
        Ideal.bourneCon_rel_iff.mpr ⟨0, B.zero_mem, u,
          (le_sup_left : Ideal.span ({u} : Set S) ≤ B) (Ideal.subset_span rfl),
          by rw [add_zero, zero_add]⟩
      exact hu (hBA ▸ huB)
    · have h01 : B.bourneCon 0 1 := by simp [hBtop]
      obtain ⟨z₁, hz₁, z₂, hz₂, hz⟩ := Ideal.bourneCon_rel_iff.mp h01
      rw [Submodule.mem_sup] at hz₁ hz₂
      obtain ⟨r₁, hr₁, a, ha, rfl⟩ := hz₁
      obtain ⟨r₂, hr₂, b, hb, rfl⟩ := hz₂
      obtain ⟨s₁, rfl⟩ := Ideal.mem_span_singleton.mp hr₁
      obtain ⟨s₂, rfl⟩ := Ideal.mem_span_singleton.mp hr₂
      have hrel : A.bourneCon (u * s₁) (1 + u * s₂) := by
        refine Ideal.bourneCon_rel_iff.mpr ⟨a, ha, b, hb, ?_⟩
        calc u * s₁ + a
            = 0 + (u * s₁ + a) := (zero_add _).symm
          _ = 1 + (u * s₂ + b) := hz
          _ = (1 + u * s₂) + b := (add_assoc 1 (u * s₂) b).symm
      have hmul := A.bourneCon.mul (A.bourneCon.refl v) hrel
      have hleft : A.bourneCon (v * (u * s₁)) 0 := by
        have hstep := A.bourneCon.mul huv (A.bourneCon.refl s₁)
        rwa [show (u * v) * s₁ = v * (u * s₁) by ring, zero_mul] at hstep
      have hright : A.bourneCon (v * (1 + u * s₂)) v := by
        have hstep := A.bourneCon.add (A.bourneCon.refl v)
          (A.bourneCon.mul huv (A.bourneCon.refl s₂))
        rwa [show v + (u * v) * s₂ = v * (1 + u * s₂) by ring, zero_mul, add_zero] at hstep
      exact A.bourneCon.trans (A.bourneCon.symm hright)
        (A.bourneCon.trans (A.bourneCon.symm hmul) hleft)

/-- Theorem 6.25 (`paper.tex:1044-1047`): for a subtractive ideal `I` of a commutative semiring `S`,
`I.bourneCon` is a `k`-maximal congruence if and only if `I` is a `k`-maximal ideal. -/
theorem isKMaximalCongruence_bourneCon_iff {I : Ideal S} [I.IsSubtractive] :
    IsKMaximalCongruence I.bourneCon ↔ IsKMaximal I := by
  rw [isKMaximalCongruence_iff, isKMaximal_iff]
  constructor
  · rintro ⟨_, hne, hmax⟩
    refine ⟨inferInstance, fun htop ↦ hne (htop ▸ Ideal.bourneCon_top), fun J hJ hIJ ↦ ?_⟩
    rcases hmax (isKCongruence_bourneCon J) (Ideal.bourneCon_mono hIJ) with hJI | hJtop
    · left
      have h0 : zeroClassIdeal J.bourneCon = zeroClassIdeal I.bourneCon :=
        congrArg zeroClassIdeal hJI
      rwa [zeroClassIdeal_bourneCon, zeroClassIdeal_bourneCon,
        @Ideal.subtractiveClosure_eq_self _ _ J hJ, Ideal.subtractiveClosure_eq_self] at h0
    · right
      have h0 := congrArg zeroClassIdeal hJtop
      rw [zeroClassIdeal_bourneCon, @Ideal.subtractiveClosure_eq_self _ _ J hJ] at h0
      exact h0.trans (zeroClassIdeal_eq_top_iff.mpr rfl)
  · rintro ⟨_, hne, hmax⟩
    refine ⟨isKCongruence_bourneCon I, fun htop ↦ hne ?_, fun ρ hρ hle ↦ ?_⟩
    · have h0 := congrArg zeroClassIdeal htop
      rw [zeroClassIdeal_bourneCon, Ideal.subtractiveClosure_eq_self] at h0
      exact h0.trans (zeroClassIdeal_eq_top_iff.mpr rfl)
    · have hIJ : I ≤ zeroClassIdeal ρ := fun x hx ↦ by
        rw [mem_zeroClassIdeal_iff]
        exact hle (Ideal.bourneCon_rel_iff.mpr
          ⟨0, I.zero_mem, x, hx, by rw [add_zero, zero_add]⟩)
      rcases hmax inferInstance hIJ with hJI | hJtop
      · left; rw [hρ.eq_bourneCon_zeroClassIdeal, hJI]
      · right; exact zeroClassIdeal_eq_top_iff.mp hJtop

/-- Theorem 6.26 (`paper.tex:1055-1057`): every `k`-prime congruence on a commutative semiring `S`
is a `k`-irreducible congruence. -/
theorem IsKPrimeCongruence.isKIrreducibleCongruence {θ : RingCon S}
    (hθ : IsKPrimeCongruence θ) : IsKIrreducibleCongruence θ := by
  obtain ⟨hK, hprime⟩ := isKPrimeCongruence_iff.mp hθ
  have hP : (zeroClassIdeal θ).IsPrime := isPrimeCongruence_iff_isPrime_zeroClassIdeal.mp hprime
  refine isKIrreducibleCongruence_iff.mpr ⟨hK, hprime.1, fun ρ₁ ρ₂ hρ₁ hρ₂ hinf ↦ ?_⟩
  have hinfI : zeroClassIdeal ρ₁ ⊓ zeroClassIdeal ρ₂ = zeroClassIdeal θ := by
    rw [← zeroClassIdeal_inf, hinf]
  rcases hP.mul_le.mp (Ideal.mul_le_inf.trans hinfI.le) with h1 | h2
  · left
    have hle : ρ₁ ≤ θ := by
      rw [hρ₁.eq_bourneCon_zeroClassIdeal, hK.eq_bourneCon_zeroClassIdeal]
      exact Ideal.bourneCon_mono h1
    exact le_antisymm hle (hinf ▸ inf_le_left)
  · right
    have hle : ρ₂ ≤ θ := by
      rw [hρ₂.eq_bourneCon_zeroClassIdeal, hK.eq_bourneCon_zeroClassIdeal]
      exact Ideal.bourneCon_mono h2
    exact le_antisymm hle (hinf ▸ inf_le_right)

/-- Theorem 6.27 (`paper.tex:1070-1072`): if `I` is a `k`-irreducible ideal of a commutative
semiring `S`, then `I.bourneCon`
is a `k`-irreducible congruence. -/
theorem IsKIrreducible.isKIrreducibleCongruence {I : Ideal S} (hI : IsKIrreducible I) :
    IsKIrreducibleCongruence I.bourneCon := by
  obtain ⟨hsub, hne, hirr⟩ := isKIrreducible_iff.mp hI
  have := hsub
  refine isKIrreducibleCongruence_iff.mpr
    ⟨isKCongruence_bourneCon I, ?_, fun ρ₁ ρ₂ hρ₁ hρ₂ hinf ↦ ?_⟩
  · intro htop
    have h0 := congrArg zeroClassIdeal htop
    rw [zeroClassIdeal_bourneCon, Ideal.subtractiveClosure_eq_self] at h0
    exact hne (h0.trans (zeroClassIdeal_eq_top_iff.mpr rfl))
  · have hinfI : zeroClassIdeal ρ₁ ⊓ zeroClassIdeal ρ₂ = I := by
      rw [← zeroClassIdeal_inf, hinf, zeroClassIdeal_bourneCon, Ideal.subtractiveClosure_eq_self]
    rcases hirr inferInstance inferInstance hinfI with h1 | h2
    · left; rw [hρ₁.eq_bourneCon_zeroClassIdeal, h1]
    · right; rw [hρ₂.eq_bourneCon_zeroClassIdeal, h2]

end GeneralSemiring

/-- Theorem 6.28 (`paper.tex:1090-1095`): in an additively idempotent commutative semiring `S`, if
`satClosure J` is `k`-irreducible, then `excellentCon J` is an excellent-irreducible
congruence. -/
theorem isExcellentIrreducibleCongruence_of_isKIrreducible_satClosure
    {S : Type*} [IdemCommSemiring S] {J : Ideal S} (hJ : IsKIrreducible (satClosure J)) :
    IsExcellentIrreducibleCongruence (excellentCon J) := by
  obtain ⟨_, hne, hirr⟩ := isKIrreducible_iff.mp hJ
  refine isExcellentIrreducibleCongruence_iff.mpr
    ⟨isExcellentCongruence_excellentCon J, ?_, fun ρ₁ ρ₂ hρ₁ hρ₂ hinf ↦ ?_⟩
  · intro htop
    have h0 := congrArg zeroClassIdeal htop
    rw [zeroClassIdeal_excellentCon] at h0
    exact hne (h0.trans (zeroClassIdeal_eq_top_iff.mpr rfl))
  · obtain ⟨J₁, rfl⟩ := isExcellentCongruence_iff.mp hρ₁
    obtain ⟨J₂, rfl⟩ := isExcellentCongruence_iff.mp hρ₂
    have hinfI : satClosure J₁ ⊓ satClosure J₂ = satClosure J := by
      rw [← zeroClassIdeal_excellentCon, ← zeroClassIdeal_excellentCon, ← zeroClassIdeal_inf,
        hinf, zeroClassIdeal_excellentCon]
    rcases hirr inferInstance inferInstance hinfI with h1 | h2
    · left; rw [← excellentCon_satClosure J₁, h1, excellentCon_satClosure]
    · right; rw [← excellentCon_satClosure J₂, h2, excellentCon_satClosure]

end CongruenceRelations

/-! ### Section 6.1.4: Absolutely `k`-Prime Ideals, Counterexample, and Sufficient Conditions -/

section AbsolutelyKPrime

/-- Theorem 6.30 (`paper.tex:1108-1110`): in an additively idempotent commutative semiring `S`,
every absolutely `k`-prime ideal is `k`-prime. -/
theorem IsAbsolutelyKPrime.isKPrime {S : Type*} [IdemCommSemiring S] {I : Ideal S}
    (hI : IsAbsolutelyKPrime I) : IsKPrime I := by
  obtain ⟨hsub, hne, hprime⟩ := isAbsolutelyKPrime_iff.mp hI
  have := hsub
  rw [isKPrime_iff]
  refine ⟨hsub, hne, fun {a b} hab ↦ ?_⟩
  have hrel : excellentCon I (a * b) (a * 0) :=
    excellentCon_rel_iff.mpr ⟨a * b, hab, by rw [add_idem, mul_zero, zero_add]⟩
  rcases hprime hrel with ha | hb
  · left
    rwa [satClosure_eq_subtractiveClosure, Ideal.subtractiveClosure_eq_self] at ha
  · right
    obtain ⟨z, hz, hbz⟩ := excellentCon_rel_iff.mp hb
    rw [zero_add] at hbz
    have hb0 : b ∈ satClosure I := mem_satClosure_iff.mpr ⟨z, hz, hbz⟩
    rwa [satClosure_eq_subtractiveClosure, Ideal.subtractiveClosure_eq_self] at hb0

section CounterexampleTheorem631

/-- Three-element additively idempotent commutative semiring `{0, 1, ∞}` (`0 < 1 < ∞` with
`+ = max`, `0 * _ = 0`, `1 * x = x`, `∞ * ∞ = ∞`), illustrating the counterexample underlying the
removal in `v2` of `v1` Theorem 6.31 ("every `k`-maximal ideal is absolutely `k`-prime"). -/
private structure Zoi3 where
  val : Fin 3
  deriving DecidableEq

private def zoi3Add (a b : Zoi3) : Zoi3 :=
  ⟨if a.val = 0 then b.val
   else if b.val = 0 then a.val
   else if a.val = 2 ∨ b.val = 2 then 2
   else 1⟩

private def zoi3Mul (a b : Zoi3) : Zoi3 :=
  ⟨if a.val = 0 ∨ b.val = 0 then 0
   else if a.val = 2 ∨ b.val = 2 then 2
   else 1⟩

private instance instZeroZoi3 : Zero Zoi3 := ⟨⟨0⟩⟩
private instance instOneZoi3 : One Zoi3 := ⟨⟨1⟩⟩
private instance instAddZoi3 : Add Zoi3 := ⟨zoi3Add⟩
private instance instMulZoi3 : Mul Zoi3 := ⟨zoi3Mul⟩

private instance instIdemCommSemiringZoi3 : IdemCommSemiring Zoi3 :=
  let c : CommSemiring Zoi3 :=
    { add := (· + ·)
      add_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide
      zero := 0
      zero_add := by rintro ⟨a⟩; revert a; decide
      add_zero := by rintro ⟨a⟩; revert a; decide
      nsmul := nsmulRec
      add_comm := by rintro ⟨a⟩ ⟨b⟩; revert a b; decide
      mul := (· * ·)
      left_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide
      right_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide
      zero_mul := by rintro ⟨a⟩; revert a; decide
      mul_zero := by rintro ⟨a⟩; revert a; decide
      mul_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide
      one := 1
      one_mul := by rintro ⟨a⟩; revert a; decide
      mul_one := by rintro ⟨a⟩; revert a; decide
      npow := npowRec
      mul_comm := by rintro ⟨a⟩ ⟨b⟩; revert a b; decide }
  let _ : Semiring Zoi3 := c.toSemiring
  let idem := IdemSemiring.ofSemiring (by rintro ⟨a⟩; revert a; decide)
  { toCommSemiring := c
    le := idem.le
    le_refl := idem.le_refl
    le_trans := idem.le_trans
    le_antisymm := idem.le_antisymm
    sup := idem.sup
    le_sup_left := idem.le_sup_left
    le_sup_right := idem.le_sup_right
    sup_le := idem.sup_le
    bot := idem.bot
    bot_le := idem.bot_le }

private theorem isKMaximal_bot_zoi3 : IsKMaximal (⊥ : Ideal Zoi3) := by
  refine isKMaximal_iff.mpr ⟨inferInstance, ?_, fun J hJ _ ↦ ?_⟩
  · intro htop
    have h1 : (1 : Zoi3) ∈ (⊥ : Ideal Zoi3) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at h1; revert h1; decide
  · by_cases h1 : (⟨1⟩ : Zoi3) ∈ J
    · exact Or.inr ((Ideal.eq_top_iff_one J).mpr h1)
    · by_cases h2 : (⟨2⟩ : Zoi3) ∈ J
      · exfalso
        have h12 : (⟨1⟩ : Zoi3) + ⟨2⟩ = ⟨2⟩ := by decide
        exact h1 (hJ.mem_of_add_mem (h12.symm ▸ h2) h2)
      · left
        refine le_antisymm (fun ⟨x⟩ hx ↦ ?_) bot_le
        rw [Submodule.mem_bot]
        match x with
        | 0 => rfl
        | 1 => exact (h1 hx).elim
        | 2 => exact (h2 hx).elim

private theorem not_isAbsolutelyKPrime_bot_zoi3 :
    ¬ IsAbsolutelyKPrime (⊥ : Ideal Zoi3) := by
  intro h
  have hmul : excellentCon (⊥ : Ideal Zoi3) (⟨2⟩ * ⟨1⟩) (⟨2⟩ * ⟨2⟩) :=
    excellentCon_rel_iff.mpr ⟨0, Submodule.zero_mem _, by decide⟩
  rcases (isAbsolutelyKPrime_iff.mp h).2.2 hmul with h2 | h12
  · obtain ⟨z, hz, h2z⟩ := mem_satClosure_iff.mp h2
    rw [Submodule.mem_bot] at hz; subst hz; revert h2z; decide
  · obtain ⟨z, hz, h12z⟩ := excellentCon_rel_iff.mp h12
    rw [Submodule.mem_bot] at hz; subst hz; revert h12z; decide

/-- Counterexample underlying the removal in `v2` of `v1` Theorem 6.31 ("every `k`-maximal ideal
is absolutely `k`-prime", replaced by a commented remark at `paper.tex:1116-1118` noting that
Lescot's zero-divisor prime congruence is weaker than Joó–Mincheva's prime congruence): in
`Zoi3 = {0, 1, ∞}` (`0 < 1 < ∞`, `+ = max`), `⊥` is `k`-maximal, yet
`excellentCon ⊥ (∞ * 1) (∞ * ∞)` holds while `∞ ∉ satClosure ⊥` and `¬ excellentCon ⊥ 1 ∞`, so
`⊥` is not absolutely `k`-prime. -/
theorem exists_idemCommSemiring_isKMaximal_not_isAbsolutelyKPrime :
    ∃ (S : Type) (_ : IdemCommSemiring S) (I : Ideal S),
      IsKMaximal I ∧ ¬ IsAbsolutelyKPrime I :=
  ⟨Zoi3, instIdemCommSemiringZoi3, ⊥, isKMaximal_bot_zoi3, not_isAbsolutelyKPrime_bot_zoi3⟩

end CounterexampleTheorem631

/-- Sufficient condition (1) underlying the `v2` revision of removed `v1` Theorem 6.31
(cf. the commented remark at `paper.tex:1116-1118`): in an additively idempotent commutative
semiring `S`, if `I` is a proper subtractive ideal such that every element outside `I` is
invertible modulo `excellentCon I`, then `I` is absolutely `k`-prime. -/
theorem isAbsolutelyKPrime_of_unit_mod_excellentCon
    {S : Type*} [IdemCommSemiring S] {I : Ideal S} [I.IsSubtractive]
    (hne : I ≠ ⊤) (hinv : ∀ a : S, a ∉ I → ∃ x : S, excellentCon I (x * a) 1) :
    IsAbsolutelyKPrime I := by
  refine isAbsolutelyKPrime_iff.mpr ⟨inferInstance, isAbsolutelyPrime_iff.mpr ⟨hne, ?_⟩⟩
  intro a b c habc
  by_cases ha : a ∈ I
  · exact Or.inl (le_satClosure I ha)
  · right
    obtain ⟨x, hx⟩ := hinv a ha
    have hmul := (excellentCon I).mul ((excellentCon I).refl x) habc
    have hleft : excellentCon I b ((x * a) * b) := by
      simpa only [one_mul] using
        (excellentCon I).mul ((excellentCon I).symm hx) ((excellentCon I).refl b)
    have hright : excellentCon I ((x * a) * c) c := by
      simpa only [one_mul] using (excellentCon I).mul hx ((excellentCon I).refl c)
    have hmid : excellentCon I ((x * a) * b) ((x * a) * c) := by
      simpa only [mul_assoc] using hmul
    exact (excellentCon I).trans hleft ((excellentCon I).trans hmid hright)

/-- In an additively idempotent commutative semiring satisfying `x + 1 = 1` identically, every
element outside a `k`-maximal ideal `I` is invertible modulo `excellentCon I`. -/
theorem IsKMaximal.exists_excellentCon_mul_one_of_add_one_eq_one
    {S : Type*} [IdemCommSemiring S] (hone : ∀ x : S, x + 1 = 1)
    {I : Ideal S} (hI : IsKMaximal I) {a : S} (ha : a ∉ I) :
    ∃ x : S, excellentCon I (x * a) 1 := by
  obtain ⟨_, _, hmax⟩ := isKMaximal_iff.mp hI
  let J : Ideal S := (I ⊔ Ideal.span ({a} : Set S)).subtractiveClosure
  have hJtop : J = ⊤ := by
    rcases hmax inferInstance (le_sup_left.trans Ideal.le_subtractiveClosure) with hJI | htop
    · exact (ha (hJI ▸ Ideal.le_subtractiveClosure
        ((le_sup_right : Ideal.span ({a} : Set S) ≤ _) (Ideal.subset_span rfl)))).elim
    · exact htop
  have h1J : (1 : S) ∈ J := hJtop ▸ Submodule.mem_top
  obtain ⟨u, _, h1u⟩ := Ideal.mem_subtractiveClosure_iff.mp h1J
  rw [Submodule.mem_sup] at h1u
  obtain ⟨z, hz, r, hr, heq⟩ := h1u
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.mp hr
  have hzx : z + a * x = 1 := heq.trans (by rw [add_comm, hone u])
  refine ⟨x, excellentCon_rel_iff.mpr ⟨z, hz, ?_⟩⟩
  calc x * a + z = z + a * x := by ring
    _ = 1 := hzx
    _ = 1 + z := by rw [add_comm, hone z]

/-- Sufficient condition (2) underlying the `v2` revision of removed `v1` Theorem 6.31
(cf. the commented remark at `paper.tex:1116-1118`): in an additively idempotent commutative
semiring `S` satisfying `x + 1 = 1` identically, every `k`-maximal ideal is absolutely
`k`-prime. -/
theorem IsKMaximal.isAbsolutelyKPrime_of_add_one_eq_one
    {S : Type*} [IdemCommSemiring S] (hone : ∀ x : S, x + 1 = 1)
    {I : Ideal S} (hI : IsKMaximal I) : IsAbsolutelyKPrime I := by
  obtain ⟨_, hne, _⟩ := isKMaximal_iff.mp hI
  exact isAbsolutelyKPrime_of_unit_mod_excellentCon hne fun _ ha ↦
    hI.exists_excellentCon_mul_one_of_add_one_eq_one hone ha

/-- Sufficient condition (3) underlying the `v2` revision of removed `v1` Theorem 6.31
(cf. the commented remark at `paper.tex:1116-1118`): in any bounded distributive lattice viewed
as a commutative semiring, every `k`-maximal ideal is absolutely `k`-prime. -/
theorem IsKMaximal.isAbsolutelyKPrime_boundedDistribLatticeSemiring
    {L : Type*} [DistribLattice L] [BoundedOrder L]
    {I : Ideal (BoundedDistribLatticeSemiring L)} (hI : IsKMaximal I) : IsAbsolutelyKPrime I :=
  hI.isAbsolutelyKPrime_of_add_one_eq_one fun _ ↦ BoundedDistribLatticeSemiring.ext (by simp)

private theorem isKMaximal_bot_bool :
    IsKMaximal (⊥ : Ideal (BoundedDistribLatticeSemiring Bool)) := by
  refine isKMaximal_iff.mpr ⟨inferInstance, ?_, fun J _ _ ↦ ?_⟩
  · intro htop
    have h1 : (1 : BoundedDistribLatticeSemiring Bool) ∈
        (⊥ : Ideal (BoundedDistribLatticeSemiring Bool)) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at h1
    cases congrArg BoundedDistribLatticeSemiring.toLattice h1
  · by_cases htrue : (⟨true⟩ : BoundedDistribLatticeSemiring Bool) ∈ J
    · exact Or.inr ((Ideal.eq_top_iff_one J).mpr htrue)
    · left
      refine le_antisymm (fun ⟨b⟩ hb ↦ ?_) bot_le
      cases b with | false => rfl | true => exact (htrue hb).elim

/-- Non-vacuity witness for the sufficient conditions on `k`-maximal ideals being absolutely
`k`-prime (underlying the `v2` revision of removed `v1` Theorem 6.31): in
`BoundedDistribLatticeSemiring Bool`, `⊥` is both `k`-maximal and absolutely `k`-prime. -/
theorem exists_idemCommSemiring_isKMaximal_and_isAbsolutelyKPrime :
    ∃ (S : Type) (_ : IdemCommSemiring S) (I : Ideal S),
      IsKMaximal I ∧ IsAbsolutelyKPrime I :=
  ⟨BoundedDistribLatticeSemiring Bool, inferInstance, ⊥, isKMaximal_bot_bool,
    isKMaximal_bot_bool.isAbsolutelyKPrime_boundedDistribLatticeSemiring⟩

end AbsolutelyKPrime

end Papers.arxiv_2601_02120
