module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Patrick Cégielski and Irène Guessarian,
"Preorder Preservation versus Congruence Preservation", arXiv:2608.22424 (v1),
https://arxiv.org/abs/2608.22424. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.GroupTheory.Semigroup.Bicyclic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Papers.arxiv_2608_22424.FryingPan
public import Papers.arxiv_2608_22424.GeneralLattices
public import Papers.arxiv_2608_22424.WordPolynomials

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Free Monoids: Affine Completeness, Preimage Lattices, and Residual Finiteness

Free monoid results of Cégielski and Guessarian (`arXiv:2608.22424v1`) under standard Lean axioms:
Section 1 (`a^n b a^n`), `\label{ex:PrimeSupport}` (1).
-/

public section

namespace Papers.arxiv_2608_22424

open FirstOrder FirstOrder.Language

section FreeMonoidBridge
variable {α : Type*}

/-- Stability for `appendLanguage` on `List α` is compatibility with `++` in both arguments. -/
theorem isAlgStable_appendLanguage_iff {r : List α → List α → Prop} :
    IsAlgStable appendLanguage r ↔
      ∀ ⦃u₁ u₂ v₁ v₂ : List α⦄, r u₁ u₂ → r v₁ v₂ → r (u₁ ++ v₁) (u₂ ++ v₂) := by
  rw [isAlgStable_iff]; refine ⟨fun h u₁ u₂ v₁ v₂ hu hv ↦ ?_, fun h _ f _ _ hxy ↦ ?_⟩
  · simpa using h AppendFunc.op (x := ![u₁, v₁]) (y := ![u₂, v₂])
      (Fin.forall_fin_two.mpr ⟨hu, hv⟩)
  · cases f; exact h (hxy 0) (hxy 1)
/-- Stable preorders for `appendLanguage` on `List α` coincide with `IsAppendPreorder`. -/
theorem isStablePreorder_appendLanguage_iff {r : List α → List α → Prop} :
    IsStablePreorder appendLanguage r ↔ IsAppendPreorder r := by
  rw [isStablePreorder_iff, isAppendPreorder_iff, isAlgStable_appendLanguage_iff]
theorem isAppendCong_congruence_appendLanguage (c : appendLanguage.Congruence (List α)) :
    IsAppendCong (fun x y ↦ c x y) := isAppendCong_iff.mpr
  ⟨c.toSetoid.iseqv, isAlgStable_appendLanguage_iff.mp (isAlgStable_congruence c)⟩
/-- Bijection between `appendLanguage.Congruence (List α)` and `{ r // IsAppendCong r }`. -/
def appendCongruenceEquivIsAppendCong :
    appendLanguage.Congruence (List α) ≃ { r : List α → List α → Prop // IsAppendCong r } where
  toFun c := ⟨fun x y ↦ c x y, isAppendCong_congruence_appendLanguage c⟩
  invFun r := congruenceOfEquivStable (isAppendCong_iff.mp r.2).1
    (isAlgStable_appendLanguage_iff.mpr (isAppendCong_iff.mp r.2).2)
  left_inv c := by ext x y; exact congruenceOfEquivStable_rel _ _
  right_inv r := Subtype.ext (funext₂ fun x y ↦ propext (congruenceOfEquivStable_rel _ _))
@[simp, grind =] theorem appendCongruenceEquivIsAppendCong_apply
    (c : appendLanguage.Congruence (List α)) :
    (appendCongruenceEquivIsAppendCong c).1 = fun x y ↦ c x y := by rfl
@[simp, grind =] theorem appendCongruenceEquivIsAppendCong_symm_rel
    (r : { r : List α → List α → Prop // IsAppendCong r }) {x y : List α} :
    appendCongruenceEquivIsAppendCong.symm r x y ↔ r.1 x y := congruenceOfEquivStable_rel _ _
theorem isCong_appendLanguage_iff {r : List α → List α → Prop} :
    (∃ c : appendLanguage.Congruence (List α), ∀ x y, c x y ↔ r x y) ↔ IsAppendCong r :=
  ⟨fun ⟨c, hc⟩ ↦ (show r = fun x y ↦ c x y from funext₂ fun x y ↦ propext (hc x y).symm) ▸
    isAppendCong_congruence_appendLanguage c, fun hr ↦ ⟨appendCongruenceEquivIsAppendCong.symm
      ⟨r, hr⟩, fun _ _ ↦ appendCongruenceEquivIsAppendCong_symm_rel ⟨r, hr⟩⟩⟩
theorem isUnaryCongPreserving_appendLanguage_iff {f : List α → List α} :
    IsUnaryCongPreserving appendLanguage f ↔ ∀ (r : List α → List α → Prop),
      IsAppendCong r → ∀ ⦃x y : List α⦄, r x y → r (f x) (f y) := by
  rw [isUnaryCongPreserving_iff]; refine ⟨fun hf r hr _ _ hxy ↦ ?_, fun hf c _ _ hxy ↦
    hf (fun u v ↦ c u v) (isAppendCong_congruence_appendLanguage c) hxy⟩
  exact (appendCongruenceEquivIsAppendCong_symm_rel ⟨r, hr⟩).mp
    (hf _ ((appendCongruenceEquivIsAppendCong_symm_rel ⟨r, hr⟩).mpr hxy))
theorem isUnaryStablePreorderPreserving_appendLanguage_iff {f : List α → List α} :
    IsUnaryStablePreorderPreserving appendLanguage f ↔ ∀ (r : List α → List α → Prop),
      IsAppendPreorder r → ∀ ⦃x y : List α⦄, r x y → r (f x) (f y) := by
  rw [isUnaryStablePreorderPreserving_iff]
  exact ⟨fun hf r hr ↦ hf (isStablePreorder_appendLanguage_iff.mpr hr),
    fun hf r hr ↦ hf r (isStablePreorder_appendLanguage_iff.mp hr)⟩
/-- Canonical `appendLanguage`-structure on `FreeMonoid α` interpreting `.op` as `*`. -/
instance instAppendLanguageStructureFreeMonoid (α : Type*) :
    appendLanguage.Structure (FreeMonoid α) where
  funMap | .op, x => x 0 * x 1
  RelMap r := r.elim
@[simp] theorem appendLanguage_funMap_op_freeMonoid (x : Fin 2 → FreeMonoid α) :
    Structure.funMap (L := appendLanguage) AppendFunc.op x = x 0 * x 1 := by rfl
/-- Canonical `appendLanguage`-isomorphism between `FreeMonoid α` and `List α`. -/
def freeMonoidEquivList (α : Type*) : FreeMonoid α ≃[appendLanguage] List α where
  toEquiv := FreeMonoid.toListEquiv
  map_fun' {n} f x := by cases f; exact FreeMonoid.toList_mul (x 0) (x 1)
  map_rel' {_} r := r.elim
theorem coe_freeMonoidEquivList : ⇑(freeMonoidEquivList α) = FreeMonoid.toList := by rfl
@[simp, grind =] theorem freeMonoidEquivList_apply (x : FreeMonoid α) :
    freeMonoidEquivList α x = x.toList := by rfl
@[simp, grind =] theorem freeMonoidEquivList_symm_apply (w : List α) :
    (freeMonoidEquivList α).symm w = FreeMonoid.ofList w := by rfl
end FreeMonoidBridge

section EquivTransport
variable {L : Language.{0, 0}}

private lemma hasFiniteIndex_comap {A B : Type*} [L.Structure A] [L.Structure B]
    (e : A →[L] B) {d : L.Congruence B} (hd : HasFiniteIndex L d) :
    HasFiniteIndex L (d.comap e) := by
  rw [hasFiniteIndex_iff] at hd ⊢
  exact Finite.of_injective (Quotient.lift (fun x ↦ d.toQuotient (e x)) fun _ _ h ↦
      Congruence.toQuotient_eq_iff.mpr h) fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂
    fun _ _ h ↦ Quotient.sound ((Congruence.toQuotient_eq_iff (c := d)).mp h)
private lemma isStablePreorder_comap_iff {A B : Type*} [L.Structure A] [L.Structure B]
    (e : A ≃[L] B) {r : B → B → Prop} :
    IsStablePreorder L (fun x y ↦ r (e x) (e y)) ↔ IsStablePreorder L r := by
  simp only [isStablePreorder_iff, isAlgStable_iff]
  refine ⟨fun ⟨hr, ht, hf⟩ ↦ ⟨fun x ↦ by simpa using hr (e.symm x), fun x y z _ _ ↦ by
    simpa using ht (x := e.symm x) (y := e.symm y) (z := e.symm z) (by simpa) (by simpa),
    fun f u v huv ↦ ?_⟩, fun ⟨hr, ht, hf⟩ ↦ ⟨fun x ↦ hr (e x), fun _ _ _ h₁ h₂ ↦ ht h₁ h₂,
    fun f _ _ huv ↦ by rw [e.map_fun, e.map_fun]; exact hf f huv⟩⟩
  have hc (w : Fin _ → B) : Structure.funMap f w = e (Structure.funMap f (e.symm ∘ w)) := by
    rw [e.map_fun]; congr 1; ext i; simp
  rw [hc u, hc v]; exact hf f (x := e.symm ∘ u) (y := e.symm ∘ v) fun i ↦ by simpa using huv i
private lemma isUnaryCongPreserving_conj_iff {A B : Type*} [L.Structure A] [L.Structure B]
    (e : A ≃[L] B) (f : A → A) :
    IsUnaryCongPreserving L f ↔ IsUnaryCongPreserving L (e ∘ f ∘ e.symm) := by
  simp only [isUnaryCongPreserving_iff]; refine ⟨fun hf d x y hxy ↦ ?_, fun hf c x y hxy ↦ ?_⟩
  · exact hf (d.comap e.toHom) (x := e.symm x) (y := e.symm y) (by simpa using hxy)
  · simpa using hf (c.comap e.symm.toHom) (x := e x) (y := e y) (by simpa using hxy)
private lemma isUnaryStablePreorderPreserving_conj_iff {A B : Type*} [L.Structure A]
    [L.Structure B] (e : A ≃[L] B) (f : A → A) :
    IsUnaryStablePreorderPreserving L f ↔ IsUnaryStablePreorderPreserving L (e ∘ f ∘ e.symm) := by
  simp only [isUnaryStablePreorderPreserving_iff]
  refine ⟨fun hf r hr x y hxy ↦ ?_, fun hf r hr x y hxy ↦ ?_⟩
  · simpa using hf ((isStablePreorder_comap_iff e).mpr hr) (x := e.symm x) (y := e.symm y)
      (by simpa)
  · simpa using hf ((isStablePreorder_comap_iff e.symm).mpr hr) (x := e x) (y := e y) (by simpa)
private lemma conj_mem_algFreezeClosure_mp {A B : Type*} [L.Structure A] [L.Structure B]
    (e : A ≃[L] B) {γ : A → A} (hγ : γ ∈ algFreezeClosure L A) :
    (e ∘ γ ∘ e.symm) ∈ algFreezeClosure L B := by
  rw [mem_algFreezeClosure_iff] at hγ; induction hγ with
  | id => exact (funext fun _ ↦ by simp : (⇑e ∘ id ∘ ⇑e.symm) = id) ▸ id_mem_algFreezeClosure
  | of_mem hg =>
    rcases mem_algFreezeSet_iff.mp hg with ⟨n, f, i, c, rfl⟩
    refine subset_algFreezeClosure (mem_algFreezeSet_iff.mpr ⟨n, f, i, e ∘ c, funext fun y ↦ ?_⟩)
    simp only [Function.comp_apply, freeze1_apply, e.map_fun]; congr 1; ext j
    by_cases hj : j = i <;> simp [hj]
  | @comp g₁ g₂ _ _ ih₁ ih₂ => exact (funext fun _ ↦ by simp : (⇑e ∘ (g₁ ∘ g₂) ∘ ⇑e.symm) =
      (⇑e ∘ g₁ ∘ ⇑e.symm) ∘ (⇑e ∘ g₂ ∘ ⇑e.symm)) ▸ comp_mem_algFreezeClosure ih₁ ih₂
private lemma cResiduallyFinite_of_equiv {A B : Type*} [L.Structure A] [L.Structure B]
    (e : A ≃[L] B) (hB : ∀ d : L.Congruence B,
      ∃ I : Set (L.Congruence B), (∀ d' ∈ I, HasFiniteIndex L d') ∧ d = sInf I)
    (c : L.Congruence A) :
    ∃ I : Set (L.Congruence A), (∀ d ∈ I, HasFiniteIndex L d) ∧ c = sInf I := by
  obtain ⟨I, hIfin, hc⟩ := hB (c.comap e.symm.toHom)
  refine ⟨(·.comap e.toHom) '' I, fun _ ⟨d, hdI, hEq⟩ ↦
    hEq ▸ hasFiniteIndex_comap e.toHom (hIfin d hdI), ?_⟩
  ext u v; simpa [Congruence.sInf_rel] using Congruence.ext_iff.mp hc (e u) (e v)
end EquivTransport

/-! ### Example `ex freez`: Quadratic word polynomials and nonlinear maps on `ℕ` -/

section ExFreez
/-- On `List α` (`[Nonempty α]`), `x ↦ u₀ ++ x ++ u₁ ++ x ++ u₂` ∉ `algFreezeClosure`. -/
theorem not_mem_algFreezeClosure_quad_list {α : Type*} [Nonempty α] (u₀ u₁ u₂ : List α) :
    (fun x : List α ↦ u₀ ++ x ++ u₁ ++ x ++ u₂) ∉ algFreezeClosure appendLanguage (List α) := by
  rw [algFreezeClosure_appendLanguage_list]; rintro ⟨u, v, heq⟩; obtain ⟨a⟩ := ‹Nonempty α›
  have h0 := congrArg List.length (congrFun heq [])
  have h1 := congrArg List.length (congrFun heq [a]); simp at h0 h1; omega
/-- On `List α` (`[Nonempty α]`), `x ↦ u₀ ++ x ++ u₁ ++ x ++ u₂` ∉ `algFreezeSet`. -/
theorem not_mem_algFreezeSet_quad_list {α : Type*} [Nonempty α] (u₀ u₁ u₂ : List α) :
    (fun x : List α ↦ u₀ ++ x ++ u₁ ++ x ++ u₂) ∉ algFreezeSet appendLanguage (List α) :=
  fun h ↦ not_mem_algFreezeClosure_quad_list u₀ u₁ u₂ (subset_algFreezeClosure h)
/-- On `FreeMonoid α` (`[Nonempty α]`), `x ↦ u₀ * x * u₁ * x * u₂` ∉ `algFreezeClosure`. -/
theorem not_mem_algFreezeClosure_quad_freeMonoid {α : Type*} [Nonempty α]
    (u₀ u₁ u₂ : FreeMonoid α) : (fun x : FreeMonoid α ↦ u₀ * x * u₁ * x * u₂) ∉
      algFreezeClosure appendLanguage (FreeMonoid α) := by
  have heq : freeMonoidEquivList α ∘ (fun x : FreeMonoid α ↦ u₀ * x * u₁ * x * u₂) ∘
      (freeMonoidEquivList α).symm = fun x ↦ u₀.toList ++ x ++ u₁.toList ++ x ++ u₂.toList :=
    funext fun _ ↦ by simp [FreeMonoid.toList_mul, List.append_assoc]
  exact fun h ↦ not_mem_algFreezeClosure_quad_list u₀.toList u₁.toList u₂.toList
    (heq ▸ conj_mem_algFreezeClosure_mp (freeMonoidEquivList α) h)
/-- On `⟨ℕ; +⟩`, `x ↦ n * x + p` (`n ≥ 2`) is outside `algFreezeClosure`. -/
theorem not_mem_algFreezeClosure_addLanguage_nat {n p : ℕ} (hn : 2 ≤ n) :
    (fun x : ℕ ↦ n * x + p) ∉ algFreezeClosure addLanguage ℕ := by
  rw [algFreezeClosure_addLanguage_nat]; rintro ⟨k, hk⟩
  have h0 := congrFun hk 0; have h1 := congrFun hk 1; simp at h0 h1; omega
/-- On `⟨ℕ; ×⟩`, `x ↦ n * x ^ p` (`n ≥ 1`, `p ≥ 2`) is outside `algFreezeClosure`. -/
theorem not_mem_algFreezeClosure_mulLanguage_nat {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    (fun x : ℕ ↦ n * x ^ p) ∉ algFreezeClosure mulLanguage ℕ := by
  rw [algFreezeClosure_mulLanguage_nat]; rintro ⟨m, hm⟩
  have h1 := congrFun hm 1; have h2 := congrFun hm 2
  simp only [one_pow, Nat.mul_one] at h1; rw [← h1] at h2
  have h4 : 4 ≤ 2 ^ p := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hp
  have := Nat.mul_left_cancel hn h2; omega
/-- On `⟨ℕ; +, ×⟩`, `x ↦ n * x ^ p` (`n ≥ 1`, `p ≥ 2`) is outside `algFreezeClosure`. -/
theorem not_mem_algFreezeClosure_addMulLanguage_nat {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    (fun x : ℕ ↦ n * x ^ p) ∉ algFreezeClosure addMulLanguage ℕ := by
  rw [algFreezeClosure_addMulLanguage_nat]; rintro ⟨m, q, hmq⟩
  have h0 := congrFun hmq 0; have h1 := congrFun hmq 1; have h2 := congrFun hmq 2
  simp only [Nat.zero_pow (by omega : 0 < p), Nat.mul_zero, Nat.zero_add, one_pow, Nat.mul_one]
    at h0 h1; rw [← h0, Nat.add_zero] at h1; rw [← h0, Nat.add_zero, ← h1] at h2
  have h4 : 4 ≤ 2 ^ p := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hp
  have := Nat.mul_left_cancel hn h2; omega
end ExFreez

/-! ### Theorem `th:freeMLat`: Affine completeness and preimage lattices on free monoids -/

section FreeMLat
theorem IsWordPolynomial.isUnaryStablePreorderPreserving {α : Type*} {f : List α → List α}
    (hf : IsWordPolynomial f) : IsUnaryStablePreorderPreserving appendLanguage f :=
  isUnaryStablePreorderPreserving_appendLanguage_iff.mpr fun _ hr _ _ hxy ↦
    hf.preserves_appendPreorder hr hxy
theorem IsWordPolynomial.isUnaryCongPreserving {α : Type*} {f : List α → List α}
    (hf : IsWordPolynomial f) : IsUnaryCongPreserving appendLanguage f :=
  hf.isUnaryStablePreorderPreserving.isUnaryCongPreserving

section
variable {α : Type*} [Nontrivial α]

theorem isUnaryCongPreserving_appendLanguage_iff_isWordPolynomial {f : List α → List α} :
    IsUnaryCongPreserving appendLanguage f ↔ IsWordPolynomial f :=
  ⟨fun hf ↦ isWordPolynomial_of_preserves_appendCong
    (isUnaryCongPreserving_appendLanguage_iff.mp hf), fun hf ↦ hf.isUnaryCongPreserving⟩
theorem isUnaryStablePreorderPreserving_appendLanguage_iff_isWordPolynomial
    {f : List α → List α} :
    IsUnaryStablePreorderPreserving appendLanguage f ↔ IsWordPolynomial f :=
  ⟨fun hf ↦ isUnaryCongPreserving_appendLanguage_iff_isWordPolynomial.mp hf.isUnaryCongPreserving,
    fun hf ↦ hf.isUnaryStablePreorderPreserving⟩
/-- **Theorem `\label{th:freeMLat}` (1)** on `List α`. -/
theorem isUnaryCongPreserving_appendLanguage_iff_isUnaryStablePreorderPreserving
    {f : List α → List α} :
    IsUnaryCongPreserving appendLanguage f ↔ IsUnaryStablePreorderPreserving appendLanguage f :=
  ⟨fun hf ↦ (isUnaryCongPreserving_appendLanguage_iff_isWordPolynomial.mp
    hf).isUnaryStablePreorderPreserving, fun hf ↦ hf.isUnaryCongPreserving⟩
/-- **Theorem `\label{th:freeMLat}` (2)** on `List α` (general and recognizable subsets). -/
theorem preimage_mem_preimageCompleteLattice_of_isUnaryCongPreserving
    {f : List α → List α} (hf : IsUnaryCongPreserving appendLanguage f) (L : Set (List α)) :
    f ⁻¹' L ∈ preimageCompleteLattice appendLanguage L :=
  (isUnaryStablePreorderPreserving_iff_forall_preimageCompleteLattice _ _).mp
    (isUnaryCongPreserving_appendLanguage_iff_isUnaryStablePreorderPreserving.mp hf) L
theorem isClosedPreimage_preimageCompleteLattice_of_isUnaryCongPreserving
    {f : List α → List α} (hf : IsUnaryCongPreserving appendLanguage f) (L : Set (List α)) :
    IsClosedPreimage f (preimageCompleteLattice appendLanguage L : Set (Set (List α))) :=
  (isUnaryStablePreorderPreserving_iff_forall_preimageCompleteLattice_isClosedPreimage _ _).mp
    (isUnaryCongPreserving_appendLanguage_iff_isUnaryStablePreorderPreserving.mp hf) L
theorem preimage_mem_preimageLattice_of_isUnaryCongPreserving_of_isRecognizable
    {f : List α → List α} (hf : IsUnaryCongPreserving appendLanguage f) {L : Set (List α)}
    (hL : IsRecognizable appendLanguage L) : f ⁻¹' L ∈ preimageLattice appendLanguage L :=
  forall_preimageLattice_of_forall_preimageCompleteLattice
    (preimage_mem_preimageCompleteLattice_of_isUnaryCongPreserving hf) L hL
theorem isClosedPreimage_preimageLattice_of_isUnaryCongPreserving_of_isRecognizable
    {f : List α → List α} (hf : IsUnaryCongPreserving appendLanguage f) {L : Set (List α)}
    (hL : IsRecognizable appendLanguage L) :
    IsClosedPreimage f (preimageLattice appendLanguage L : Set (Set (List α))) :=
  (preserves_finiteIndex_stablePreorder_iff_forall_preimageLattice_isClosedPreimage _ _).mp
    (isUnaryCongPreserving_appendLanguage_iff_isUnaryStablePreorderPreserving.mp
      hf).preserves_finiteIndex_stablePreorder L hL
/-- **Theorem `\label{th:freeMLat}` (1)** transported to `FreeMonoid α`. -/
theorem isUnaryCongPreserving_appendLanguage_freeMonoid_iff_isUnaryStablePreorderPreserving
    {f : FreeMonoid α → FreeMonoid α} :
    IsUnaryCongPreserving appendLanguage f ↔
      IsUnaryStablePreorderPreserving appendLanguage f := by
  let e := freeMonoidEquivList α
  rw [isUnaryCongPreserving_conj_iff e f, isUnaryStablePreorderPreserving_conj_iff e f]
  exact isUnaryCongPreserving_appendLanguage_iff_isUnaryStablePreorderPreserving
/-- **Theorem `\label{th:freeMLat}` (2)** on `FreeMonoid α` (general and recognizable). -/
theorem preimage_mem_preimageCompleteLattice_freeMonoid_of_isUnaryCongPreserving
    {f : FreeMonoid α → FreeMonoid α} (hf : IsUnaryCongPreserving appendLanguage f)
    (L : Set (FreeMonoid α)) : f ⁻¹' L ∈ preimageCompleteLattice appendLanguage L :=
  (isUnaryStablePreorderPreserving_iff_forall_preimageCompleteLattice _ _).mp
    (isUnaryCongPreserving_appendLanguage_freeMonoid_iff_isUnaryStablePreorderPreserving.mp hf) L
theorem isClosedPreimage_preimageCompleteLattice_freeMonoid_of_isUnaryCongPreserving
    {f : FreeMonoid α → FreeMonoid α} (hf : IsUnaryCongPreserving appendLanguage f)
    (L : Set (FreeMonoid α)) :
    IsClosedPreimage f (preimageCompleteLattice appendLanguage L : Set (Set (FreeMonoid α))) :=
  (isUnaryStablePreorderPreserving_iff_forall_preimageCompleteLattice_isClosedPreimage _ _).mp
    (isUnaryCongPreserving_appendLanguage_freeMonoid_iff_isUnaryStablePreorderPreserving.mp hf) L
theorem preimage_mem_preimageLattice_freeMonoid_of_isUnaryCongPreserving_of_isRecognizable
    {f : FreeMonoid α → FreeMonoid α} (hf : IsUnaryCongPreserving appendLanguage f)
    {L : Set (FreeMonoid α)} (hL : IsRecognizable appendLanguage L) :
    f ⁻¹' L ∈ preimageLattice appendLanguage L :=
  forall_preimageLattice_of_forall_preimageCompleteLattice
    (preimage_mem_preimageCompleteLattice_freeMonoid_of_isUnaryCongPreserving hf) L hL
theorem isClosedPreimage_preimageLattice_freeMonoid_of_isUnaryCongPreserving_of_isRecognizable
    {f : FreeMonoid α → FreeMonoid α} (hf : IsUnaryCongPreserving appendLanguage f)
    {L : Set (FreeMonoid α)} (hL : IsRecognizable appendLanguage L) :
    IsClosedPreimage f (preimageLattice appendLanguage L : Set (Set (FreeMonoid α))) :=
  (preserves_finiteIndex_stablePreorder_iff_forall_preimageLattice_isClosedPreimage _ _).mp
    (isUnaryCongPreserving_appendLanguage_freeMonoid_iff_isUnaryStablePreorderPreserving.mp
      hf).preserves_finiteIndex_stablePreorder L hL
end
end FreeMLat

/-! ### Section 1 motivating non-recognizable example: $a^n b a^n$ -/

section MotivatingExample
variable {α : Type*}

/-- The non-recognizable mirror-concatenation language $\{a^n b a^n \mid n \in \mathbb{N}\}$. -/
def mirrorConcatLang (a b : α) : Set (List α) :=
  { w | ∃ n : ℕ, w = List.replicate n a ++ [b] ++ List.replicate n a }
theorem mirrorConcatLang_def (a b : α) : mirrorConcatLang a b =
    { w | ∃ n : ℕ, w = List.replicate n a ++ [b] ++ List.replicate n a } := by rfl
@[simp, grind =] theorem mem_mirrorConcatLang_iff {a b : α} {w : List α} :
    w ∈ mirrorConcatLang a b ↔
      ∃ n : ℕ, w = List.replicate n a ++ [b] ++ List.replicate n a := by rfl
/-- The word polynomial $f(x) = x b x$ on `List α`. -/
def mirrorConcatMap (b : α) (x : List α) : List α := x ++ [b] ++ x
theorem mirrorConcatMap_def (b : α) : mirrorConcatMap b = fun x ↦ x ++ [b] ++ x := by rfl
@[simp, grind =] theorem mirrorConcatMap_apply (b : α) (x : List α) :
    mirrorConcatMap b x = x ++ [b] ++ x := by rfl
theorem isWordPolynomial_mirrorConcatMap (b : α) : IsWordPolynomial (mirrorConcatMap b) :=
  isWordPolynomial_iff.mpr ⟨[], [ [b], [] ], fun x ↦ by simp [List.append_assoc]⟩
theorem isUnaryCongPreserving_mirrorConcatMap (b : α) :
    IsUnaryCongPreserving appendLanguage (mirrorConcatMap b) :=
  (isWordPolynomial_mirrorConcatMap b).isUnaryCongPreserving
theorem preimage_mirrorConcatMap_mirrorConcatLang (a b : α) :
    mirrorConcatMap b ⁻¹' mirrorConcatLang a b = { w | ∃ n : ℕ, w = List.replicate n a } := by
  ext w; simp only [Set.mem_preimage, mem_mirrorConcatLang_iff, mirrorConcatMap_apply,
    Set.mem_ofPred_eq]; refine ⟨fun ⟨n, heq⟩ ↦ ?_, fun ⟨n, h⟩ ↦ ⟨n, h ▸ rfl⟩⟩
  have hlen : w.length = n := by have h := congrArg List.length heq; simp at h; omega
  exact ⟨n, (List.append_inj (by simpa only [List.append_assoc] using heq) (by simp [hlen])).1⟩
private lemma replicate_b_replicate_idx_eq {a b : α} (hab : a ≠ b) {n i : ℕ}
    (h : (List.replicate n a ++ [b] ++ List.replicate n a)[i]? = some b) : i = n := by
  rcases lt_trichotomy i n with hlt | rfl | hgt
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
      List.getElem?_replicate] at h
    simp only [hlt, ↓reduceIte, Option.some.injEq] at h; exact absurd h hab
  · rfl
  · rw [List.append_assoc, List.getElem?_append_right (by simp; omega), List.length_replicate,
      List.singleton_append, show i - n = (i - n - 1) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_replicate] at h; split_ifs at h; exact absurd (Option.some.inj h) hab
/-- `mirrorConcatLang a b` (`a ≠ b`) is not `appendLanguage`-recognizable. -/
theorem not_isRecognizable_mirrorConcatLang {a b : α} (hab : a ≠ b) :
    ¬ IsRecognizable appendLanguage (mirrorConcatLang a b) := by
  intro hrec; let s := syntacticCong appendLanguage (mirrorConcatLang a b)
  have _ : Finite s.Quotient :=
    hasFiniteIndex_iff.mp (isRecognizable_iff_hasFiniteIndex_syntacticCong.mp hrec)
  refine (Finite.of_injective (fun n ↦ s.quotMk (List.replicate n a)) fun m n hmn ↦ ?_).false
  let γ : List α → List α := fun x ↦ [] ++ x ++ ([b] ++ List.replicate m a)
  obtain ⟨k, hk⟩ := (syntacticCong_rel.mp (Congruence.quotMk_eq_iff.mp hmn) γ
    (algFreezeClosure_appendLanguage_list ▸ ⟨[], [b] ++ List.replicate m a, rfl⟩)).mp
    ⟨m, by simp [γ]⟩
  have hlen : n + (m + 1) = k + (k + 1) := by
    simpa [γ, List.length_append] using congrArg List.length hk
  have hkn := replicate_b_replicate_idx_eq hab (i := n) (by rw [← hk]; simp [γ]); omega
private lemma subsingleton_preimage_mirrorConcatLang_of_mem {a b : α} (hab : a ≠ b)
    {u v : List α} (huv : b ∈ u ∨ b ∈ v) :
    ((fun x : List α ↦ u ++ x ++ v) ⁻¹' mirrorConcatLang a b).Subsingleton := by
  intro x₁ ⟨n₁, h1⟩ x₂ ⟨n₂, h2⟩; have hn : n₁ = n₂ := by
    rcases huv with hu | hv
    · rcases List.mem_iff_getElem.mp hu with ⟨i, hi, hui⟩
      have hg {x n} (hx : u ++ x ++ v = List.replicate n a ++ [b] ++ List.replicate n a) :=
        replicate_b_replicate_idx_eq hab (n := n) (i := i) (by rw [← hx,
          List.getElem?_append_left (by simp; omega), List.getElem?_append_left hi,
          List.getElem?_eq_getElem hi, hui])
      exact (hg h1).symm.trans (hg h2)
    · rcases List.mem_iff_getElem.mp hv with ⟨j, hj, hvj⟩
      have hg {x n} (hx : u ++ x ++ v = List.replicate n a ++ [b] ++ List.replicate n a) :=
        And.intro (replicate_b_replicate_idx_eq hab (i := u.length + x.length + j) (by
          rw [← hx, List.getElem?_append_right (by simp), List.length_append,
            Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, hvj]))
          (by have h := congrArg List.length hx; simp at h; omega)
      have := hg h1; have := hg h2; omega
  subst hn; exact List.append_cancel_left (List.append_cancel_right (h1.trans h2.symm))
/-- `(mirrorConcatMap b) ⁻¹' mirrorConcatLang a b` lies in `preimageCompleteLattice`. -/
theorem preimage_mirrorConcatMap_mem_preimageCompleteLattice (a b : α) :
    mirrorConcatMap b ⁻¹' mirrorConcatLang a b ∈
      preimageCompleteLattice appendLanguage (mirrorConcatLang a b) :=
  (isUnaryStablePreorderPreserving_iff_forall_preimageCompleteLattice appendLanguage _).mp
    (isWordPolynomial_mirrorConcatMap b).isUnaryStablePreorderPreserving (mirrorConcatLang a b)
/-- When `a ≠ b`, `(mirrorConcatMap b) ⁻¹' mirrorConcatLang a b` is outside `preimageLattice`. -/
theorem preimage_mirrorConcatMap_not_mem_preimageLattice {a b : α} (hab : a ≠ b) :
    mirrorConcatMap b ⁻¹' mirrorConcatLang a b ∉
      preimageLattice appendLanguage (mirrorConcatLang a b) := by
  rw [preimage_mirrorConcatMap_mirrorConcatLang, mem_preimageLattice_iff_dnf]
  rintro ⟨F, hF, hAeq⟩
  have hsub_fin : ∀ Γ ∈ F, (⋂ γ ∈ Γ, γ ⁻¹' mirrorConcatLang a b).Finite := fun Γ hΓ ↦ by
    have hsub : (⋂ γ ∈ Γ, γ ⁻¹' mirrorConcatLang a b) ⊆
        { w | ∃ n : ℕ, w = List.replicate n a } := fun _ hx ↦ hAeq ▸ Set.mem_biUnion hΓ hx
    by_cases hne : Γ.Nonempty
    · obtain ⟨γ, hγ⟩ := hne; have hγcl := hF Γ hΓ γ hγ
      rw [algFreezeClosure_appendLanguage_list] at hγcl; rcases hγcl with ⟨u, v, rfl⟩
      have hinter : (⋂ δ ∈ Γ, δ ⁻¹' mirrorConcatLang a b) ⊆
          (fun x ↦ u ++ x ++ v) ⁻¹' mirrorConcatLang a b := Set.biInter_subset_of_mem hγ
      by_cases huv : b ∈ u ∨ b ∈ v
      · exact ((subsingleton_preimage_mirrorConcatLang_of_mem hab huv).anti hinter).finite
      · push Not at huv; suffices (⋂ δ ∈ Γ, δ ⁻¹' mirrorConcatLang a b) = ∅ by simp [this]
        refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
        rcases hsub hx with ⟨n, rfl⟩; rcases hinter hx with ⟨m, hm⟩; dsimp only at hm
        have hb : b ∈ u ++ List.replicate n a ++ v := by rw [hm]; simp
        simp only [List.mem_append, huv.1, huv.2, List.mem_replicate, false_or, or_false] at hb
        exact hab hb.2.symm
    · obtain ⟨n, hn⟩ := hsub (by simp [Finset.not_nonempty_iff_eq_empty.mp hne] : ([b] : _) ∈ _)
      have : 1 = n := by simpa using congrArg List.length hn
      subst this; exact False.elim (hab (List.singleton_inj.mp (by simpa using hn)).symm)
  exact (show Set.range (fun n : ℕ ↦ List.replicate n a) = { w | ∃ n, w = List.replicate n a }
    from by ext; simp [eq_comm]) ▸ (Set.infinite_range_of_injective fun _ _ h ↦ by
      simpa using congrArg List.length h) <| (hAeq ▸ F.finite_toSet.biUnion hsub_fin)
end MotivatingExample

/-! ### Example `ex:PrimeSupport` (1): Residual finiteness vs c-residual finiteness -/

section ExPrimeSupport
open Semigroup (BicyclicMonoid)

private def truncLenCong (α : Type*) (N : ℕ) : appendLanguage.Congruence (List α) :=
  congruenceOfEquivStable (r := fun x y ↦ x = y ∨ (N < x.length ∧ N < y.length))
    ⟨fun _ ↦ Or.inl rfl, by rintro x y (rfl | ⟨hx, hy⟩); exacts [Or.inl rfl, Or.inr ⟨hy, hx⟩],
     by rintro x y z (rfl | ⟨hx, hy⟩) h₂; exacts [h₂, h₂.elim (fun h ↦ h ▸ Or.inr ⟨hx, hy⟩)
          fun ⟨_, hz⟩ ↦ Or.inr ⟨hx, hz⟩]⟩
    (isAlgStable_appendLanguage_iff.mpr fun _ _ _ _ hu hv ↦ by
      rcases hu with rfl | ⟨_, _⟩ <;> rcases hv with rfl | ⟨_, _⟩ <;>
        first | exact Or.inl rfl | exact Or.inr ⟨by simp; omega, by simp; omega⟩)
private lemma truncLenCong_rel {α : Type*} {N : ℕ} {x y : List α} :
    truncLenCong α N x y ↔ x = y ∨ (N < x.length ∧ N < y.length) :=
  congruenceOfEquivStable_rel _ _
private lemma hasFiniteIndex_truncLenCong {β : Type*} [Finite β] [Nonempty β] (N : ℕ) :
    HasFiniteIndex appendLanguage (truncLenCong β N) := by
  classical
  rw [hasFiniteIndex_iff]; obtain ⟨b₀⟩ := ‹Nonempty β›
  refine Finite.of_surjective (Option.elim · ((truncLenCong β N).toQuotient
    (List.replicate (N + 1) b₀)) fun p : Σ k : Fin (N + 1), Fin k → β ↦
      (truncLenCong β N).toQuotient (List.ofFn p.2)) fun q ↦ Quotient.inductionOn q fun w ↦
    if hw : w.length ≤ N then ⟨some ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, fun i ↦ w[i]⟩,
      congrArg _ List.ofFn_getElem⟩ else ⟨none, Congruence.toQuotient_eq_iff.mpr
      (truncLenCong_rel.mpr (Or.inr ⟨by simp, by omega⟩))⟩
/-- `List α` is residually finite in the usual sense (`\label{ex:PrimeSupport}` (1)). -/
theorem residuallyFinite_appendLanguage_list {α : Type*} {u v : List α} (huv : u ≠ v) :
    ∃ (M : Type) (_ : appendLanguage.Structure M) (_ : Finite M)
      (φ : List α →[appendLanguage] M), φ u ≠ φ v := by
  classical
  let F := u.toFinset ∪ v.toFinset; let eF := F.equivFin
  let π (c : α) : Option (Fin F.card) := if hc : c ∈ F then some (eF ⟨c, hc⟩) else none
  let c := truncLenCong (Option (Fin F.card)) (max u.length v.length)
  let mapHom : List α →[appendLanguage] List (Option (Fin F.card)) :=
    ⟨List.map π, fun {_} f _ ↦ by cases f; simp [List.map_append], fun {_} r ↦ r.elim⟩
  refine ⟨c.Quotient, inferInstance, hasFiniteIndex_iff.mp (hasFiniteIndex_truncLenCong _),
    c.quotMk.comp mapHom, fun heq ↦ huv ?_⟩
  rcases truncLenCong_rel.mp (Congruence.quotMk_eq_iff.mp heq) with hmap | ⟨huN, _⟩
  · change List.map π u = List.map π v at hmap
    refine List.ext_getElem (by simpa using congrArg List.length hmap) fun i hi₁ hi₂ ↦ ?_
    have hi : π u[i] = π v[i] := by simpa [hi₁, hi₂] using congrArg (fun l ↦ l[i]?) hmap
    have hiu : u[i] ∈ F := Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem hi₁))
    have hiv : v[i] ∈ F := Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem hi₂))
    simp only [π, hiu, ↓reduceDIte, hiv, Option.some.injEq] at hi
    exact congrArg Subtype.val (eF.injective hi)
  · exact absurd huN (by have : (mapHom u).length = u.length := List.length_map _; omega)
private lemma bot_eq_sInf_hasFiniteIndex_of_sep {A : Type*} [appendLanguage.Structure A]
    (hsep : ∀ ⦃u v : A⦄, u ≠ v → ∃ (M : Type) (_ : appendLanguage.Structure M) (_ : Finite M)
      (φ : A →[appendLanguage] M), φ u ≠ φ v) : (⊥ : appendLanguage.Congruence A) =
      sInf { c : appendLanguage.Congruence A | HasFiniteIndex appendLanguage c } := by
  refine le_antisymm bot_le fun u v h ↦ ?_; by_contra huv; obtain ⟨M, _, _, φ, hne⟩ := hsep huv
  exact hne ((Congruence.ker_rel φ).mp (Congruence.sInf_rel.mp h (Congruence.ker φ)
    (hasFiniteIndex_iff.mpr (Finite.of_injective _ (Congruence.kerLift_injective φ)))))
/-- The equality congruence `⊥` on `List α` is the infimum of finite-index congruences. -/
theorem bot_eq_sInf_hasFiniteIndex_appendLanguage_list (α : Type*) :
    (⊥ : appendLanguage.Congruence (List α)) =
      sInf { c : appendLanguage.Congruence (List α) | HasFiniteIndex appendLanguage c } :=
  bot_eq_sInf_hasFiniteIndex_of_sep fun _ _ h ↦ residuallyFinite_appendLanguage_list h
/-- `FreeMonoid α` is residually finite in the usual sense (`\label{ex:PrimeSupport}` (1)). -/
theorem residuallyFinite_appendLanguage_freeMonoid {α : Type*} {u v : FreeMonoid α}
    (huv : u ≠ v) : ∃ (M : Type) (_ : appendLanguage.Structure M) (_ : Finite M)
      (φ : FreeMonoid α →[appendLanguage] M), φ u ≠ φ v :=
  let ⟨M, _, hfin, φ, hφ⟩ := residuallyFinite_appendLanguage_list
    (fun h ↦ huv ((freeMonoidEquivList α).injective h))
  ⟨M, inferInstance, hfin, φ.comp (freeMonoidEquivList α).toHom, hφ⟩
/-- The equality congruence `⊥` on `FreeMonoid α` is the infimum of finite-index congruences. -/
theorem bot_eq_sInf_hasFiniteIndex_appendLanguage_freeMonoid (α : Type*) :
    (⊥ : appendLanguage.Congruence (FreeMonoid α)) =
      sInf { c : appendLanguage.Congruence (FreeMonoid α) | HasFiniteIndex appendLanguage c } :=
  bot_eq_sInf_hasFiniteIndex_of_sep fun _ _ h ↦ residuallyFinite_appendLanguage_freeMonoid h

/-- Canonical `appendLanguage`-structure on `BicyclicMonoid` interpreting `.op` as `*`. -/
instance instAppendLanguageStructureBicyclicMonoid : appendLanguage.Structure BicyclicMonoid where
  funMap | .op, x => x 0 * x 1
  RelMap r := r.elim
@[simp] theorem appendLanguage_funMap_op_bicyclic (x : Fin 2 → BicyclicMonoid) :
    Structure.funMap (L := appendLanguage) AppendFunc.op x = x 0 * x 1 := by rfl
private noncomputable def bicyclicLetterMap {α : Type*} (a b c : α) : BicyclicMonoid := by
  classical
  exact if c = a then BicyclicMonoid.p else if c = b then BicyclicMonoid.q else 1
/-- Surjective homomorphism `List α →[appendLanguage] BicyclicMonoid` (`a ↦ p`, `b ↦ q`). -/
noncomputable def bicyclicWordHom {α : Type*} (a b : α) :
    List α →[appendLanguage] BicyclicMonoid where
  toFun w := (w.map (bicyclicLetterMap a b)).prod
  map_fun' {n} f x := by cases f; simp [List.map_append, List.prod_append]
  map_rel' {_} r := r.elim
@[simp] theorem bicyclicWordHom_nil {α : Type*} (a b : α) : bicyclicWordHom a b [] = 1 := by rfl
theorem bicyclicWordHom_append {α : Type*} (a b : α) (u v : List α) :
    bicyclicWordHom a b (u ++ v) = bicyclicWordHom a b u * bicyclicWordHom a b v :=
  by change ((u ++ v).map _).prod = _; rw [List.map_append, List.prod_append]; rfl
@[simp] theorem bicyclicWordHom_singleton_left {α : Type*} (a b : α) :
    bicyclicWordHom a b [a] = BicyclicMonoid.p :=
  by change ([a].map _).prod = _; simp [bicyclicLetterMap]
@[simp] theorem bicyclicWordHom_singleton_right {α : Type*} {a b : α} (hab : a ≠ b) :
    bicyclicWordHom a b [b] = BicyclicMonoid.q :=
  by change ([b].map _).prod = _; simp [bicyclicLetterMap, hab.symm]
theorem bicyclicWordHom_replicate_pair {α : Type*} {a b : α} (hab : a ≠ b) (m n : ℕ) :
    bicyclicWordHom a b (List.replicate m b ++ List.replicate n a) = ⟨m, n⟩ := by
  rw [bicyclicWordHom_append]
  change ((List.replicate m b).map _).prod * ((List.replicate n a).map _).prod = _
  simp only [List.map_replicate, List.prod_replicate, bicyclicLetterMap, hab.symm, ↓reduceIte]
  exact BicyclicMonoid.q_pow_mul_p_pow m n
theorem bicyclicWordHom_surjective {α : Type*} {a b : α} (hab : a ≠ b) :
    Function.Surjective (bicyclicWordHom a b) := fun x ↦
  ⟨List.replicate x.left b ++ List.replicate x.right a, bicyclicWordHom_replicate_pair hab _ _⟩
/-- Kernel of `bicyclicWordHom a b` (`a ≠ b`) is not c-residually finite. -/
theorem not_isCResiduallyFinite_ker_bicyclicWordHom {α : Type*} {a b : α} (hab : a ≠ b) :
    ¬ ∃ I : Set (appendLanguage.Congruence (List α)),
      (∀ d ∈ I, HasFiniteIndex appendLanguage d) ∧
        Congruence.ker (bicyclicWordHom a b) = sInf I := by
  rintro ⟨I, hIfin, hc⟩; let φ := bicyclicWordHom a b
  let s (x : BicyclicMonoid) : List α := List.replicate x.left b ++ List.replicate x.right a
  have hs (x) : φ (s x) = x := bicyclicWordHom_replicate_pair hab x.left x.right
  have hba : φ [b, a] = BicyclicMonoid.q * BicyclicMonoid.p := by
    rw [show ([b, a] : List α) = [b] ++ [a] from rfl, bicyclicWordHom_append,
      bicyclicWordHom_singleton_right hab, bicyclicWordHom_singleton_left]
  have hc_ba : Congruence.ker φ [b, a] [] := by
    rw [hc, Congruence.sInf_rel]; intro d hdI
    have hker (x y) (h : φ x = φ y) : d x y := sInf_le hdI <| by rwa [← hc, Congruence.ker_rel]
    have _ : Finite d.Quotient := hasFiniteIndex_iff.mp (hIfin d hdI)
    let d' : Con BicyclicMonoid :=
      { r := fun x y ↦ d (s x) (s y)
        iseqv := ⟨fun _ ↦ d.refl _, fun h ↦ d.symm h, fun h₁ h₂ ↦ d.trans h₁ h₂⟩
        mul' := fun hwx hyz ↦ d.trans (hker _ _ (by rw [hs, bicyclicWordHom_append, hs, hs]))
          (d.trans ((isAppendCong_iff.mp (isAppendCong_congruence_appendLanguage d)).2 hwx hyz)
            (hker _ _ (by rw [bicyclicWordHom_append, hs, hs, hs]))) }
    have _ : Finite d'.Quotient := Finite.of_injective (Quotient.lift (fun x ↦
        d.toQuotient (s x)) fun _ _ ↦ Congruence.toQuotient_eq_iff.mpr) fun q₁ q₂ ↦
      Quotient.inductionOn₂ q₁ q₂ fun _ _ h ↦ Quotient.sound (Congruence.toQuotient_eq_iff.mp h)
    have h10 := (BicyclicMonoid.con_eq_bot_or_minGroupCon_le d').resolve_left (fun hbot ↦
      (Finite.of_injective (fun x : BicyclicMonoid ↦ (x : d'.Quotient)) fun _ _ h ↦ by
        have h := (Con.eq d').mp h; rwa [hbot] at h).false)
      (BicyclicMonoid.minGroupCon_idem_rel 1 0)
    exact d.trans (hker _ _ (by rw [hs, hba, BicyclicMonoid.q_mul_p]; rfl))
      (d.trans h10 (hker _ _ (by rw [hs, bicyclicWordHom_nil, BicyclicMonoid.idem_zero])))
  rw [Congruence.ker_rel, hba, bicyclicWordHom_nil] at hc_ba
  exact BicyclicMonoid.q_mul_p_ne_one hc_ba
/-- For `[Nontrivial α]`, `List α` is not c-residually finite (`\label{ex:PrimeSupport}` (1)). -/
theorem not_isCResiduallyFinite_appendLanguage_list {α : Type*} [Nontrivial α] :
    ¬ ∀ c : appendLanguage.Congruence (List α),
      ∃ I : Set (appendLanguage.Congruence (List α)),
        (∀ d ∈ I, HasFiniteIndex appendLanguage d) ∧ c = sInf I := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact fun h ↦ not_isCResiduallyFinite_ker_bicyclicWordHom hab (h _)
/-- For `[Nontrivial α]`, `FreeMonoid α` is not c-residually finite. -/
theorem not_isCResiduallyFinite_appendLanguage_freeMonoid {α : Type*} [Nontrivial α] :
    ¬ ∀ c : appendLanguage.Congruence (FreeMonoid α),
      ∃ I : Set (appendLanguage.Congruence (FreeMonoid α)),
        (∀ d ∈ I, HasFiniteIndex appendLanguage d) ∧ c = sInf I :=
  fun h ↦ not_isCResiduallyFinite_appendLanguage_list
    (cResiduallyFinite_of_equiv (freeMonoidEquivList α).symm h)

private lemma bot_eq_sInf_fryingPanCongAdd_zero : (⊥ : addLanguage.Congruence ℕ) =
    sInf { c : addLanguage.Congruence ℕ | ∃ k : ℕ+, c = fryingPanCongAdd 0 k } := by
  refine le_antisymm bot_le fun x y h ↦ ?_; rw [Congruence.bot_rel]; rw [Congruence.sInf_rel] at h
  let k : ℕ+ := ⟨max x y + 1, Nat.succ_pos _⟩
  rcases fryingPanRel_iff.mp (fryingPanCongAdd_rel.mp (h _ ⟨k, rfl⟩)) with rfl | ⟨_, _, hmod⟩
  · rfl
  · change x % k = y % k at hmod
    rwa [Nat.mod_eq_of_lt (by dsimp [k]; omega), Nat.mod_eq_of_lt (by dsimp [k]; omega)] at hmod
private lemma list_eq_replicate_of_subsingleton {α : Type*} [Subsingleton α] (a₀ : α)
    (w : List α) : w = List.replicate w.length a₀ :=
  List.ext_getElem (by simp) fun _ _ _ ↦ Subsingleton.elim _ _
private def listToAddCong {α : Type*} (a₀ : α) (c : appendLanguage.Congruence (List α)) :
    addLanguage.Congruence ℕ :=
  congruenceOfEquivStable (r := fun m n ↦ c (List.replicate m a₀) (List.replicate n a₀))
    ⟨fun _ ↦ c.refl _, fun h ↦ c.symm h, fun h₁ h₂ ↦ c.trans h₁ h₂⟩
    (isAlgStable_iff.mpr fun f _ _ hxy ↦ by
      cases f; simp only [addLanguage_funMap_add, List.replicate_add]
      exact (isAppendCong_iff.mp (isAppendCong_congruence_appendLanguage c)).2 (hxy 0) (hxy 1))
private lemma listToAddCong_rel {α : Type*} (a₀ : α) (c : appendLanguage.Congruence (List α))
    {m n : ℕ} : listToAddCong a₀ c m n ↔
      c (List.replicate m a₀) (List.replicate n a₀) := congruenceOfEquivStable_rel _ _
private def addToListCong (α : Type*) (d : addLanguage.Congruence ℕ) :
    appendLanguage.Congruence (List α) :=
  congruenceOfEquivStable (r := fun u v ↦ d u.length v.length)
    ⟨fun _ ↦ d.refl _, fun h ↦ d.symm h, fun h₁ h₂ ↦ d.trans h₁ h₂⟩
    (isAlgStable_appendLanguage_iff.mpr fun u₁ u₂ v₁ v₂ hu hv ↦ by
      simp only [List.length_append]
      simpa using d.fun_equiv AddOpFunc.add (x := ![u₁.length, v₁.length])
        (y := ![u₂.length, v₂.length]) fun i ↦ by fin_cases i <;> assumption)
private lemma addToListCong_rel {α : Type*} (d : addLanguage.Congruence ℕ) {u v : List α} :
    addToListCong α d u v ↔ d u.length v.length := congruenceOfEquivStable_rel _ _
private lemma hasFiniteIndex_addToListCong {α : Type*} (d : addLanguage.Congruence ℕ)
    (hd : HasFiniteIndex addLanguage d) : HasFiniteIndex appendLanguage (addToListCong α d) :=
  hasFiniteIndex_iff.mpr (have := hasFiniteIndex_iff.mp hd; Finite.of_injective (Quotient.lift
    (fun w ↦ d.toQuotient w.length) fun _ _ h ↦ Congruence.toQuotient_eq_iff.mpr
      ((addToListCong_rel d).mp h)) fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ h ↦
    Quotient.sound ((addToListCong_rel d).mpr (Congruence.toQuotient_eq_iff.mp h)))
/-- For `[Subsingleton α]`, `List α` is c-residually finite (`\label{ex:PrimeSupport}` (1)). -/
theorem isCResiduallyFinite_appendLanguage_list_of_subsingleton {α : Type*} [Subsingleton α]
    (c : appendLanguage.Congruence (List α)) :
    ∃ I : Set (appendLanguage.Congruence (List α)),
      (∀ d ∈ I, HasFiniteIndex appendLanguage d) ∧ c = sInf I := by
  by_cases hne : Nonempty α
  · obtain ⟨a₀⟩ := hne
    rcases addLanguage_congruence_eq_bot_or_fryingPan (listToAddCong a₀ c) with hbot | ⟨a, k, hk⟩
    · refine ⟨{ d | ∃ k : ℕ+, d = addToListCong α (fryingPanCongAdd 0 k) }, fun _ ⟨k, hk⟩ ↦
        hk ▸ hasFiniteIndex_addToListCong _ (hasFiniteIndex_fryingPanCongAdd 0 k), ?_⟩
      ext u v; rw [Congruence.sInf_rel]; refine ⟨fun huv _ ⟨k, hk⟩ ↦ hk ▸ ?_, fun h ↦ ?_⟩
      · have hlen : u.length = v.length := Congruence.bot_rel.mp <| hbot ▸
          (listToAddCong_rel a₀ c).mpr (by rwa [← list_eq_replicate_of_subsingleton a₀ u,
            ← list_eq_replicate_of_subsingleton a₀ v])
        exact (addToListCong_rel _).mpr (hlen ▸ (fryingPanCongAdd 0 k).refl u.length)
      · have hbot' : (⊥ : addLanguage.Congruence ℕ) u.length v.length := by
          rw [bot_eq_sInf_fryingPanCongAdd_zero, Congruence.sInf_rel]
          rintro _ ⟨k, rfl⟩; exact (addToListCong_rel _).mp (h _ ⟨k, rfl⟩)
        rw [list_eq_replicate_of_subsingleton a₀ u, list_eq_replicate_of_subsingleton a₀ v,
          Congruence.bot_rel.mp hbot']; exact c.refl _
    · have hceq : c = addToListCong α (fryingPanCongAdd a k) := by
        ext u v; rw [addToListCong_rel, ← hk, listToAddCong_rel,
          ← list_eq_replicate_of_subsingleton a₀ u, ← list_eq_replicate_of_subsingleton a₀ v]
      exact ⟨{c}, fun _ hd ↦ Set.mem_singleton_iff.mp hd ▸
        hceq ▸ hasFiniteIndex_addToListCong _ (hasFiniteIndex_fryingPanCongAdd a k), by simp⟩
  · have : IsEmpty α := not_nonempty_iff.mp hne
    let _ : Subsingleton c.Quotient := ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun x y ↦
      congrArg _ (by cases x with | cons a _ => exact (IsEmpty.false a).elim | nil => cases y with
        | cons b _ => exact (IsEmpty.false b).elim | nil => rfl)⟩
    exact ⟨{c}, fun _ hd ↦ Set.mem_singleton_iff.mp hd ▸ (hasFiniteIndex_iff.mpr inferInstance),
      by simp⟩
/-- `List α` is c-residually finite if and only if `Subsingleton α`. -/
theorem isCResiduallyFinite_appendLanguage_list_iff_subsingleton {α : Type*} :
    (∀ c : appendLanguage.Congruence (List α),
      ∃ I : Set (appendLanguage.Congruence (List α)),
        (∀ d ∈ I, HasFiniteIndex appendLanguage d) ∧ c = sInf I) ↔ Subsingleton α :=
  ⟨fun h ↦ not_nontrivial_iff_subsingleton.mp
    fun _ ↦ not_isCResiduallyFinite_appendLanguage_list h,
   fun _ c ↦ isCResiduallyFinite_appendLanguage_list_of_subsingleton c⟩
/-- For `[Subsingleton α]`, `FreeMonoid α` is c-residually finite. -/
theorem isCResiduallyFinite_appendLanguage_freeMonoid_of_subsingleton {α : Type*} [Subsingleton α]
    (c : appendLanguage.Congruence (FreeMonoid α)) :
    ∃ I : Set (appendLanguage.Congruence (FreeMonoid α)),
      (∀ d ∈ I, HasFiniteIndex appendLanguage d) ∧ c = sInf I :=
  cResiduallyFinite_of_equiv (freeMonoidEquivList α)
    isCResiduallyFinite_appendLanguage_list_of_subsingleton c
/-- `FreeMonoid α` is c-residually finite if and only if `Subsingleton α`. -/
theorem isCResiduallyFinite_appendLanguage_freeMonoid_iff_subsingleton {α : Type*} :
    (∀ c : appendLanguage.Congruence (FreeMonoid α),
      ∃ I : Set (appendLanguage.Congruence (FreeMonoid α)),
        (∀ d ∈ I, HasFiniteIndex appendLanguage d) ∧ c = sInf I) ↔ Subsingleton α :=
  ⟨fun h ↦ not_nontrivial_iff_subsingleton.mp fun _ ↦
    not_isCResiduallyFinite_appendLanguage_freeMonoid h,
   fun _ c ↦ isCResiduallyFinite_appendLanguage_freeMonoid_of_subsingleton c⟩
end ExPrimeSupport

end Papers.arxiv_2608_22424
