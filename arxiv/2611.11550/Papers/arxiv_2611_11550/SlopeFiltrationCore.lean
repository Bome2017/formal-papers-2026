module

public import Papers.arxiv_2611_11550.TensorExpansion
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Canonical Slope Filtration: Existence and Uniqueness

This file formalizes the Harder--Narasimhan slope filtration structure (`SlopeFiltration`), its
construction (`canonicalSlopeFiltration`), and its uniqueness (`slopeFiltration_ext`) from
Section 4 of `arXiv:2611.11550v1` (*Linear bound for commuting matrix algebra II* by Caihua Luo,
Xu Song, and Yilin Zeng). All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11550

private theorem nontrivial_submodule_of_ne_bot {F U : Type*} [Field F] [AddCommGroup U]
    [Module F U] {X : Submodule F U} (hX : X ≠ ⊥) : Nontrivial X := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX
  exact ⟨⟨⟨x, hx⟩, 0, by simp [hx0]⟩⟩

section SlopeFiltrationDefs

variable {F U W : Type*} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]

/-- The quotient block $F_{i+1} / F_i$ associated to a flag $F_0 \le \cdots \le F_n$. -/
abbrev blockQuot {V : Type*} [AddCommGroup V] [Module F V] {n : ℕ}
    (flag : Fin (n + 1) → Submodule F V) (i : Fin n) : Type _ :=
  flag i.succ ⧸ (flag i.castSucc).comap (flag i.succ).subtype

private theorem sum_fin_telescope (f : ℕ → ℕ) (n : ℕ) (hf : ∀ i < n, f i ≤ f (i + 1)) :
    ∑ i : Fin n, (f (i.val + 1) - f i.val) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))]
      have h0n : f 0 ≤ f n := by
        clear ih; induction n with
        | zero => exact le_rfl
        | succ k hk => exact (hk (fun i hi ↦ hf i (by omega))).trans (hf k (by omega))
      have hn := hf n (Nat.lt_succ_self n); omega

theorem finrank_blockQuot {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n : ℕ} (flag : Fin (n + 1) → Submodule F V) (hmono : Monotone flag) (i : Fin n) :
    Module.finrank F (blockQuot flag i) + Module.finrank F (flag i.castSucc) =
      Module.finrank F (flag i.succ) := by
  have hq := Submodule.finrank_quotient_add_finrank ((flag i.castSucc).comap (flag i.succ).subtype)
  rwa [(Submodule.comapSubtypeEquivOfLe (hmono i.castSucc_le_succ)).finrank_eq] at hq

theorem sum_finrank_blockQuot {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n : ℕ} (flag : Fin (n + 1) → Submodule F V) (hmono : Monotone flag)
    (h0 : flag 0 = ⊥) (hlast : flag (Fin.last n) = ⊤) :
    ∑ i : Fin n, Module.finrank F (blockQuot flag i) = Module.finrank F V := by
  let f : ℕ → ℕ := fun k ↦
    Module.finrank F (flag ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩)
  have hsub : ∀ i : Fin n,
      Module.finrank F (blockQuot flag i) = f (i.val + 1) - f i.val := fun i ↦ by
    have hq := finrank_blockQuot flag hmono i
    have hi1 : (⟨min i.val n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) =
        i.castSucc := Fin.ext (min_eq_left i.isLt.le)
    have hi2 : (⟨min (i.val + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) =
        i.succ := Fin.ext (min_eq_left i.isLt)
    dsimp [f]; rw [hi1, hi2]; omega
  have hf : ∀ k < n, f k ≤ f (k + 1) := fun k hk ↦
    Submodule.finrank_mono (hmono (Fin.mk_le_mk.mpr (by omega)))
  simp_rw [hsub]; rw [sum_fin_telescope f n hf]
  have h0' : f 0 = 0 := by
    dsimp [f]
    rw [show (⟨min 0 n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) = 0 from
      Fin.ext (Nat.zero_min n), h0, finrank_bot]
  have hn' : f n = Module.finrank F V := by
    dsimp [f]
    rw [show (⟨min n n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) = Fin.last n from
      Fin.ext (min_self n), hlast, finrank_top]
  rw [h0', hn', Nat.sub_zero]

/-- The $F$-linear map restricting and descending $s \in S$ to the diagonal block
$U_{i+1}/U_i \to W_{i+1}/W_i$. -/
def blockMapHom (S : Submodule F (U →ₗ[F] W)) {n : ℕ}
    (domFlag : Fin (n + 1) → Submodule F U) (codFlag : Fin (n + 1) → Submodule F W)
    (hcod : ∀ j, codFlag j = matSpaceImage S (domFlag j)) (i : Fin n) :
    S →ₗ[F] (blockQuot domFlag i →ₗ[F] blockQuot codFlag i) where
  toFun s := Submodule.mapQ ((domFlag i.castSucc).comap (domFlag i.succ).subtype)
    ((codFlag i.castSucc).comap (codFlag i.succ).subtype)
    (s.1.restrict fun _ hx ↦ (hcod i.succ).symm ▸ apply_mem_matSpaceImage s.2 hx)
    fun _ hx ↦ (hcod i.castSucc).symm ▸ apply_mem_matSpaceImage s.2 hx
  map_add' _ _ := by ext ⟨x⟩; simp [Submodule.mapQ_apply]; rfl
  map_smul' _ _ := by ext ⟨x⟩; simp [Submodule.mapQ_apply]; rfl

@[simp]
theorem blockMapHom_apply_mk (S : Submodule F (U →ₗ[F] W)) {n : ℕ}
    (domFlag : Fin (n + 1) → Submodule F U) (codFlag : Fin (n + 1) → Submodule F W)
    (hcod : ∀ j, codFlag j = matSpaceImage S (domFlag j)) (i : Fin n)
    (s : S) (x : domFlag i.succ) :
    blockMapHom S domFlag codFlag hcod i s (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ⟨s.1 x.1, (hcod i.succ).symm ▸ apply_mem_matSpaceImage s.2 x.2⟩ := by rfl

/-- The diagonal block matrix space $S_i \subseteq \mathrm{Hom}_F(U_{i+1}/U_i, W_{i+1}/W_i)$. -/
def diagBlock (S : Submodule F (U →ₗ[F] W)) {n : ℕ}
    (domFlag : Fin (n + 1) → Submodule F U) (codFlag : Fin (n + 1) → Submodule F W)
    (hcod : ∀ j, codFlag j = matSpaceImage S (domFlag j)) (i : Fin n) :
    Submodule F (blockQuot domFlag i →ₗ[F] blockQuot codFlag i) :=
  LinearMap.range (blockMapHom S domFlag codFlag hcod i)

theorem diagBlock_def (S : Submodule F (U →ₗ[F] W)) {n : ℕ}
    (domFlag : Fin (n + 1) → Submodule F U) (codFlag : Fin (n + 1) → Submodule F W)
    (hcod : ∀ j, codFlag j = matSpaceImage S (domFlag j)) (i : Fin n) :
    diagBlock S domFlag codFlag hcod i =
      LinearMap.range (blockMapHom S domFlag codFlag hcod i) := by
  rfl

@[simp]
theorem mem_diagBlock_iff (S : Submodule F (U →ₗ[F] W)) {n : ℕ}
    (domFlag : Fin (n + 1) → Submodule F U) (codFlag : Fin (n + 1) → Submodule F W)
    (hcod : ∀ j, codFlag j = matSpaceImage S (domFlag j)) (i : Fin n)
    (t : blockQuot domFlag i →ₗ[F] blockQuot codFlag i) :
    t ∈ diagBlock S domFlag codFlag hcod i ↔
      ∃ s : S, blockMapHom S domFlag codFlag hcod i s = t := Iff.rfl

/-- A Harder--Narasimhan slope filtration of a matrix space $S \subseteq \mathrm{Hom}_F(U, W)$. -/
structure SlopeFiltration (S : Submodule F (U →ₗ[F] W)) where
  /-- The number of diagonal blocks $s$. -/
  len : ℕ
  /-- The domain flag $0 = U_0 < U_1 < \cdots < U_s = U$. -/
  domFlag : Fin (len + 1) → Submodule F U
  /-- The codomain flag $0 = W_0 < W_1 < \cdots < W_s = W$. -/
  codFlag : Fin (len + 1) → Submodule F W
  domFlag_strictMono : StrictMono domFlag
  domFlag_zero : domFlag 0 = ⊥
  domFlag_last : domFlag (Fin.last len) = ⊤
  codFlag_eq : ∀ i, codFlag i = matSpaceImage S (domFlag i)
  codFlag_strictMono : StrictMono codFlag
  codFlag_zero : codFlag 0 = ⊥
  codFlag_last : codFlag (Fin.last len) = ⊤
  diagBlock_balanced : ∀ i : Fin len,
    IsRatioBalanced (diagBlock S domFlag codFlag codFlag_eq i)
  slopes_strictMono : StrictMono fun i : Fin len ↦
    (Module.finrank F (blockQuot codFlag i) : ℝ) /
      (Module.finrank F (blockQuot domFlag i) : ℝ)

namespace SlopeFiltration

variable {S : Submodule F (U →ₗ[F] W)}

/-- The domain block quotient $U_{i+1} / U_i$. -/
abbrev blockDom (Fl : SlopeFiltration S) (i : Fin Fl.len) : Type _ := blockQuot Fl.domFlag i

/-- The codomain block quotient $W_{i+1} / W_i$. -/
abbrev blockCod (Fl : SlopeFiltration S) (i : Fin Fl.len) : Type _ := blockQuot Fl.codFlag i

/-- The domain block dimension $b_i = \dim(U_{i+1}/U_i)$. -/
abbrev blockDomDim (Fl : SlopeFiltration S) (i : Fin Fl.len) : ℕ := Module.finrank F (Fl.blockDom i)

/-- The codomain block dimension $a_i = \dim(W_{i+1}/W_i)$. -/
abbrev blockCodDim (Fl : SlopeFiltration S) (i : Fin Fl.len) : ℕ := Module.finrank F (Fl.blockCod i)

/-- The slope $a_i / b_i$ of the $i$-th block. -/
abbrev slope (Fl : SlopeFiltration S) (i : Fin Fl.len) : ℝ :=
  (Fl.blockCodDim i : ℝ) / (Fl.blockDomDim i : ℝ)

/-- The $i$-th diagonal block matrix space
$S_i \subseteq \mathrm{Hom}_F(U_{i+1}/U_i, W_{i+1}/W_i)$. -/
def diagBlockOf (Fl : SlopeFiltration S) (i : Fin Fl.len) :
    Submodule F (Fl.blockDom i →ₗ[F] Fl.blockCod i) :=
  diagBlock S Fl.domFlag Fl.codFlag Fl.codFlag_eq i

theorem diagBlockOf_def (Fl : SlopeFiltration S) (i : Fin Fl.len) :
    Fl.diagBlockOf i = diagBlock S Fl.domFlag Fl.codFlag Fl.codFlag_eq i := by rfl

/-- The canonical surjective quotient map $S \to S_i$ onto the $i$-th diagonal block. -/
def toDiagBlock (Fl : SlopeFiltration S) (i : Fin Fl.len) : S →ₗ[F] Fl.diagBlockOf i :=
  (blockMapHom S Fl.domFlag Fl.codFlag Fl.codFlag_eq i).rangeRestrict

theorem toDiagBlock_surjective (Fl : SlopeFiltration S) (i : Fin Fl.len) :
    Function.Surjective (Fl.toDiagBlock i) := LinearMap.surjective_rangeRestrict _

theorem len_pos (Fl : SlopeFiltration S) (hU : 0 < Module.finrank F U) : 0 < Fl.len := by
  by_contra h0
  have hlen : Fl.len = 0 := Nat.eq_zero_of_not_pos h0
  have : Nontrivial U := Module.nontrivial_of_finrank_pos hU
  have hEq : (0 : Fin (Fl.len + 1)) = Fin.last Fl.len := Fin.ext (by simp [hlen])
  exact (bot_lt_top (α := Submodule F U)).ne (by rw [← Fl.domFlag_zero, hEq, Fl.domFlag_last])

theorem blockDomDim_pos (Fl : SlopeFiltration S) (i : Fin Fl.len) : 0 < Fl.blockDomDim i :=
  (Fl.diagBlock_balanced i).finrank_domain_pos

theorem blockCodDim_pos (Fl : SlopeFiltration S) (i : Fin Fl.len) : 0 < Fl.blockCodDim i :=
  (Fl.diagBlock_balanced i).finrank_codomain_pos

theorem slope_pos (Fl : SlopeFiltration S) (i : Fin Fl.len) : 0 < Fl.slope i :=
  div_pos (Nat.cast_pos.mpr (Fl.blockCodDim_pos i)) (Nat.cast_pos.mpr (Fl.blockDomDim_pos i))

theorem slope_lt_slope (Fl : SlopeFiltration S) {i j : Fin Fl.len} (hij : i < j) :
    Fl.slope i < Fl.slope j := Fl.slopes_strictMono hij

theorem sum_blockDomDim (Fl : SlopeFiltration S) [FiniteDimensional F U] :
    ∑ i : Fin Fl.len, Fl.blockDomDim i = Module.finrank F U :=
  sum_finrank_blockQuot Fl.domFlag Fl.domFlag_strictMono.monotone Fl.domFlag_zero Fl.domFlag_last

theorem sum_blockCodDim (Fl : SlopeFiltration S) [FiniteDimensional F W] :
    ∑ i : Fin Fl.len, Fl.blockCodDim i = Module.finrank F W :=
  sum_finrank_blockQuot Fl.codFlag Fl.codFlag_strictMono.monotone Fl.codFlag_zero Fl.codFlag_last

@[ext (iff := false)]
theorem ext {Fl₁ Fl₂ : SlopeFiltration S} (hlen : Fl₁.len = Fl₂.len)
    (hdom : ∀ i : Fin (Fl₁.len + 1), Fl₁.domFlag i = Fl₂.domFlag (Fin.cast (by rw [hlen]) i)) :
    Fl₁ = Fl₂ := by
  cases Fl₁ with | mk l₁ d₁ c₁ _ _ _ hc₁ _ _ _ _ _ =>
  cases Fl₂ with | mk l₂ d₂ c₂ _ _ _ hc₂ _ _ _ _ _ =>
  dsimp at hlen hdom; subst hlen
  have hd : d₁ = d₂ := funext fun i ↦ hdom i; subst hd
  have hc : c₁ = c₂ := funext fun i ↦ (hc₁ i).trans (hc₂ i).symm; subst hc; rfl

end SlopeFiltration

end SlopeFiltrationDefs

section FiltrationExistenceAndUniqueness

variable {F U W : Type*} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]

private def IsMinimizer (S : Submodule F (U →ₗ[F] W)) (X : Submodule F U) : Prop :=
  (Module.finrank F (matSpaceImage S X) : ℝ) = minExpansion S * (Module.finrank F X : ℝ)

private theorem isMinimizer_iff_ratio [FiniteDimensional F U] (S : Submodule F (U →ₗ[F] W))
    {X : Submodule F U} (hX : X ≠ ⊥) :
    IsMinimizer S X ↔
      (Module.finrank F (matSpaceImage S X) : ℝ) / (Module.finrank F X : ℝ) = minExpansion S := by
  have : Nontrivial X := nontrivial_submodule_of_ne_bot hX
  rw [IsMinimizer, div_eq_iff (Nat.cast_pos.mpr (Module.finrank_pos_iff.mpr inferInstance)).ne']

private theorem isMinimizer_sup_and_inf [FiniteDimensional F U] [FiniteDimensional F W]
    {S : Submodule F (U →ₗ[F] W)} {X Y : Submodule F U}
    (hX : IsMinimizer S X) (hY : IsMinimizer S Y) :
    IsMinimizer S (X ⊔ Y) ∧ IsMinimizer S (X ⊓ Y) := by
  have h1 := minExpansion_mul_finrank_le S (X ⊔ Y)
  have h2 := minExpansion_mul_finrank_le S (X ⊓ Y)
  have hdimU : (Module.finrank F ↥(X ⊔ Y) : ℝ) + (Module.finrank F ↥(X ⊓ Y) : ℝ) =
      (Module.finrank F X : ℝ) + (Module.finrank F Y : ℝ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq X Y
  have hdimW :
      (Module.finrank F (matSpaceImage S (X ⊔ Y)) : ℝ) +
          (Module.finrank F (matSpaceImage S (X ⊓ Y)) : ℝ) ≤
        (Module.finrank F (matSpaceImage S X) : ℝ) +
          (Module.finrank F (matSpaceImage S Y) : ℝ) := by
    have hle := Submodule.finrank_mono (matSpaceImage_inf_le S X Y)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (matSpaceImage S X) (matSpaceImage S Y)
    rw [← matSpaceImage_sup S X Y] at hadd
    exact_mod_cast show Module.finrank F (matSpaceImage S (X ⊔ Y)) +
      Module.finrank F (matSpaceImage S (X ⊓ Y)) ≤
      Module.finrank F (matSpaceImage S X) + Module.finrank F (matSpaceImage S Y) by omega
  have hsum : minExpansion S * (Module.finrank F ↥(X ⊔ Y) : ℝ) +
      minExpansion S * (Module.finrank F ↥(X ⊓ Y) : ℝ) =
      (Module.finrank F (matSpaceImage S X) : ℝ) + (Module.finrank F (matSpaceImage S Y) : ℝ) := by
    rw [← mul_add, hdimU, mul_add, ← hX, ← hY]
  constructor <;> exact le_antisymm (by linarith) (by assumption)

private theorem exists_largest_minimizer [FiniteDimensional F U] [FiniteDimensional F W]
    (S : Submodule F (U →ₗ[F] W)) (hU : 0 < Module.finrank F U) :
    ∃ U₁ : Submodule F U, IsMinimizer S U₁ ∧ U₁ ≠ ⊥ ∧
      ∀ X : Submodule F U, IsMinimizer S X → X ≤ U₁ := by
  let D : Set ℕ := { Module.finrank F X | (X : Submodule F U) (_ : IsMinimizer S X) }
  obtain ⟨X₀, hX₀, hmin⟩ := exists_minimizer_submodule S hU
  have hX0min : IsMinimizer S X₀ := (isMinimizer_iff_ratio S hX₀).mpr hmin
  have hbdd : BddAbove D :=
    ⟨Module.finrank F U, by rintro _ ⟨X, -, rfl⟩; exact Submodule.finrank_le X⟩
  have hDne : D.Nonempty := ⟨Module.finrank F X₀, X₀, hX0min, rfl⟩
  have hmem := Nat.sSup_mem hDne hbdd
  dsimp only [D, Set.mem_ofPred_eq] at hmem
  obtain ⟨U₁, hU1min, hU1fin⟩ := hmem
  refine ⟨U₁, hU1min, fun hbot ↦ ?_, fun X hX ↦ ?_⟩
  · have : Nontrivial X₀ := nontrivial_submodule_of_ne_bot hX₀
    have hpos : 0 < Module.finrank F X₀ := Module.finrank_pos_iff.mpr inferInstance
    have hle : Module.finrank F X₀ ≤ Module.finrank F U₁ := by
      rw [hU1fin]; exact le_csSup hbdd ⟨X₀, hX0min, rfl⟩
    rw [hbot, finrank_bot] at hle; omega
  · have hle : Module.finrank F ↥(U₁ ⊔ X) ≤ Module.finrank F U₁ := by
      rw [hU1fin]; exact le_csSup hbdd ⟨U₁ ⊔ X, (isMinimizer_sup_and_inf hU1min hX).1, rfl⟩
    have heq := Submodule.eq_of_le_of_finrank_eq (le_sup_left : U₁ ≤ U₁ ⊔ X)
      (le_antisymm (Submodule.finrank_mono le_sup_left) hle)
    rw [heq]; exact le_sup_right

private def grSub {V : Type*} [AddCommGroup V] [Module F V] {n : ℕ}
    (flag : Fin (n + 1) → Submodule F V) (Z : Submodule F V) (i : Fin n) :
    Submodule F (blockQuot flag i) :=
  ((Z ⊓ flag i.succ).comap (flag i.succ).subtype).map
    ((flag i.castSucc).comap (flag i.succ).subtype).mkQ

private theorem finrank_grSub_add {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {n : ℕ} (flag : Fin (n + 1) → Submodule F V)
    (hmono : Monotone flag) (Z : Submodule F V) (i : Fin n) :
    Module.finrank F (grSub flag Z i) + Module.finrank F ↥(Z ⊓ flag i.castSucc) =
      Module.finrank F ↥(Z ⊓ flag i.succ) := by
  let A : Submodule F (flag i.succ) := (Z ⊓ flag i.succ).comap (flag i.succ).subtype
  let K : Submodule F (flag i.succ) := (flag i.castSucc).comap (flag i.succ).subtype
  let f : A →ₗ[F] blockQuot flag i := K.mkQ.comp A.subtype
  have hrange : LinearMap.range f = grSub flag Z i := by ext y; simp [f, grSub, A, K]
  have hle := hmono i.castSucc_le_succ
  have hker : LinearMap.ker f ≃ₗ[F] ↥(Z ⊓ flag i.castSucc) :=
    { toFun := fun ⟨⟨x, hxA⟩, hker⟩ ↦ ⟨x.1, ⟨hxA.1, (Submodule.Quotient.mk_eq_zero K).mp hker⟩⟩
      map_add' := by rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; rfl
      map_smul' := by rintro _ ⟨⟨_, _⟩, _⟩; rfl
      invFun := fun ⟨z, hzZ, hzF⟩ ↦
        ⟨⟨⟨z, hle hzF⟩, ⟨hzZ, hle hzF⟩⟩, (Submodule.Quotient.mk_eq_zero K).mpr hzF⟩
      left_inv := by rintro ⟨⟨⟨_, _⟩, _⟩, _⟩; rfl
      right_inv := by rintro ⟨_, _⟩; rfl }
  have hr := LinearMap.finrank_range_add_finrank_ker f
  rwa [hrange, hker.finrank_eq, (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq] at hr

private theorem sum_finrank_grSub {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {n : ℕ} (flag : Fin (n + 1) → Submodule F V)
    (hmono : Monotone flag) (h0 : flag 0 = ⊥) (hlast : flag (Fin.last n) = ⊤)
    (Z : Submodule F V) :
    ∑ i : Fin n, Module.finrank F (grSub flag Z i) = Module.finrank F Z := by
  let f : ℕ → ℕ := fun k ↦
    Module.finrank F ↥(Z ⊓ flag ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩)
  have hsub : ∀ i : Fin n, Module.finrank F (grSub flag Z i) = f (i.val + 1) - f i.val := fun i ↦ by
    have hq := finrank_grSub_add flag hmono Z i
    have hi1 : (⟨min i.val n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) =
        i.castSucc := Fin.ext (min_eq_left i.isLt.le)
    have hi2 : (⟨min (i.val + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) =
        i.succ := Fin.ext (min_eq_left i.isLt)
    dsimp [f]; rw [hi1, hi2]; omega
  have hf : ∀ k < n, f k ≤ f (k + 1) := fun k hk ↦
    Submodule.finrank_mono (inf_le_inf_left Z (hmono (Fin.mk_le_mk.mpr (by omega))))
  simp_rw [hsub]; rw [sum_fin_telescope f n hf]
  have h0' : f 0 = 0 := by
    dsimp [f]
    rw [show (⟨min 0 n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) = 0 from
      Fin.ext (Nat.zero_min n), h0, inf_bot_eq, finrank_bot]
  have hn' : f n = Module.finrank F Z := by
    dsimp [f]
    rw [show (⟨min n n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) = Fin.last n from
      Fin.ext (min_self n), hlast, inf_top_eq]
  rw [h0', hn', Nat.sub_zero]

private theorem matSpaceImage_grSub_le {S : Submodule F (U →ₗ[F] W)}
    (Fl : SlopeFiltration S) (X : Submodule F U) (i : Fin Fl.len) :
    matSpaceImage (Fl.diagBlockOf i) (grSub Fl.domFlag X i) ≤
      grSub Fl.codFlag (matSpaceImage S X) i := by
  rw [matSpaceImage_def, iSup₂_le_iff]; rintro t ⟨s, rfl⟩
  rw [Submodule.map_le_iff_le_comap]; rintro _ ⟨⟨x, hxF⟩, hxA, rfl⟩
  simp only [Submodule.mem_comap]
  change blockMapHom S Fl.domFlag Fl.codFlag Fl.codFlag_eq i s
      (Submodule.Quotient.mk ⟨x, hxF⟩) ∈ grSub Fl.codFlag (matSpaceImage S X) i
  rw [blockMapHom_apply_mk]
  have hsx : s.1 x ∈ Fl.codFlag i.succ := by
    rw [Fl.codFlag_eq i.succ]; exact apply_mem_matSpaceImage s.2 hxF
  exact ⟨⟨s.1 x, hsx⟩, ⟨apply_mem_matSpaceImage s.2 hxA.1, hsx⟩, rfl⟩

private theorem slopeFiltration_first_block_spec [FiniteDimensional F U]
    [FiniteDimensional F W] {S : Submodule F (U →ₗ[F] W)}
    (Fl : SlopeFiltration S) (hU : 0 < Module.finrank F U) :
    let i0 : Fin Fl.len := ⟨0, Fl.len_pos hU⟩
    let i1 : Fin (Fl.len + 1) := ⟨1, Nat.succ_lt_succ (Fl.len_pos hU)⟩
    Fl.slope i0 = minExpansion S ∧ IsMinimizer S (Fl.domFlag i1) ∧
      ∀ X : Submodule F U, IsMinimizer S X → X ≤ Fl.domFlag i1 := by
  intro i0 i1
  have hU1_ne : Fl.domFlag i1 ≠ ⊥ := by
    have hsub := Fl.domFlag_strictMono
      (Fin.lt_def.mpr (by simp [i1] : (0 : Fin (Fl.len + 1)).val < i1.val))
    rw [Fl.domFlag_zero] at hsub; exact hsub.ne'
  have h1dom : Fl.blockDomDim i0 = Module.finrank F (Fl.domFlag i1) := by
    have hq := finrank_blockQuot Fl.domFlag Fl.domFlag_strictMono.monotone i0
    have h0 : Module.finrank F (Fl.domFlag i0.castSucc) = 0 := by
      rw [show i0.castSucc = 0 from rfl, Fl.domFlag_zero, finrank_bot]
    have h1 : Module.finrank F (Fl.domFlag i0.succ) = Module.finrank F (Fl.domFlag i1) :=
      congrArg (fun M : Submodule F U ↦ Module.finrank F M)
        (show Fl.domFlag i0.succ = Fl.domFlag i1 from rfl)
    change Fl.blockDomDim i0 + _ = _ at hq; omega
  have h1cod : Fl.blockCodDim i0 = Module.finrank F (Fl.codFlag i1) := by
    have hq := finrank_blockQuot Fl.codFlag Fl.codFlag_strictMono.monotone i0
    have h0 : Module.finrank F (Fl.codFlag i0.castSucc) = 0 := by
      rw [show i0.castSucc = 0 from rfl, Fl.codFlag_zero, finrank_bot]
    have h1 : Module.finrank F (Fl.codFlag i0.succ) = Module.finrank F (Fl.codFlag i1) :=
      congrArg (fun M : Submodule F W ↦ Module.finrank F M)
        (show Fl.codFlag i0.succ = Fl.codFlag i1 from rfl)
    change Fl.blockCodDim i0 + _ = _ at hq; omega
  have h1slope : Fl.slope i0 =
      (Module.finrank F (matSpaceImage S (Fl.domFlag i1)) : ℝ) /
        (Module.finrank F (Fl.domFlag i1) : ℝ) := by
    rw [← Fl.codFlag_eq i1, SlopeFiltration.slope, h1dom, h1cod]
  have hblock : ∀ (X : Submodule F U) (i : Fin Fl.len),
      Fl.slope i * (Module.finrank F (grSub Fl.domFlag X i) : ℝ) ≤
        (Module.finrank F (grSub Fl.codFlag (matSpaceImage S X) i) : ℝ) := fun X i ↦
    ((Fl.diagBlock_balanced i).finrank_image_ge (grSub Fl.domFlag X i)).trans
      (Nat.cast_le.mpr (Submodule.finrank_mono (matSpaceImage_grSub_le Fl X i)))
  have hsumDom : ∀ X : Submodule F U,
      ∑ i : Fin Fl.len, (Module.finrank F (grSub Fl.domFlag X i) : ℝ) = Module.finrank F X :=
    fun X ↦ by rw [← Nat.cast_sum, sum_finrank_grSub Fl.domFlag Fl.domFlag_strictMono.monotone
      Fl.domFlag_zero Fl.domFlag_last]
  have hsumCod : ∀ X : Submodule F U,
      ∑ i : Fin Fl.len, (Module.finrank F (grSub Fl.codFlag (matSpaceImage S X) i) : ℝ) =
        Module.finrank F (matSpaceImage S X) := fun X ↦ by
    rw [← Nat.cast_sum, sum_finrank_grSub Fl.codFlag Fl.codFlag_strictMono.monotone
      Fl.codFlag_zero Fl.codFlag_last]
  have hle0 : ∀ i : Fin Fl.len, Fl.slope i0 ≤ Fl.slope i := fun i ↦
    Fl.slopes_strictMono.monotone (show i0 ≤ i from Nat.zero_le i.val)
  have hbound : ∀ X : Submodule F U,
      Fl.slope i0 * (Module.finrank F X : ℝ) ≤ (Module.finrank F (matSpaceImage S X) : ℝ) := fun X ↦
    calc Fl.slope i0 * (Module.finrank F X : ℝ)
        = ∑ i : Fin Fl.len, Fl.slope i0 * (Module.finrank F (grSub Fl.domFlag X i) : ℝ) := by
            rw [← hsumDom X, Finset.mul_sum]
      _ ≤ ∑ i : Fin Fl.len, Fl.slope i * (Module.finrank F (grSub Fl.domFlag X i) : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hle0 i) (Nat.cast_nonneg _)
      _ ≤ (Module.finrank F (matSpaceImage S X) : ℝ) := by
            rw [← hsumCod X]; exact Finset.sum_le_sum fun i _ ↦ hblock X i
  have hslopeEq : Fl.slope i0 = minExpansion S := by
    apply le_antisymm
    · have : Nontrivial U := Module.nontrivial_of_finrank_pos hU
      refine le_minExpansion inferInstance fun X hX ↦ ?_
      have : Nontrivial X := nontrivial_submodule_of_ne_bot hX
      exact (le_div_iff₀ (Nat.cast_pos.mpr
        (Module.finrank_pos_iff.mpr inferInstance))).mpr (hbound X)
    · exact h1slope ▸ minExpansion_le S hU1_ne
  refine ⟨hslopeEq, (isMinimizer_iff_ratio S hU1_ne).mpr (h1slope.symm.trans hslopeEq),
    fun X hX ↦ ?_⟩
  have hsum_zero : ∑ i : Fin Fl.len,
      (Fl.slope i - Fl.slope i0) * (Module.finrank F (grSub Fl.domFlag X i) : ℝ) ≤ 0 := by
    calc _ ≤ ∑ i : Fin Fl.len, ((Module.finrank F (grSub Fl.codFlag (matSpaceImage S X) i) : ℝ) -
            Fl.slope i0 * (Module.finrank F (grSub Fl.domFlag X i) : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ by linarith [hblock X i]
      _ = (Module.finrank F (matSpaceImage S X) : ℝ) - Fl.slope i0 * (Module.finrank F X : ℝ) := by
          rw [Finset.sum_sub_distrib, hsumCod X, ← Finset.mul_sum, hsumDom X]
      _ = 0 := by rw [hslopeEq, hX, sub_self]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin Fl.len)),
      0 ≤ (Fl.slope i - Fl.slope i0) * (Module.finrank F (grSub Fl.domFlag X i) : ℝ) := fun i _ ↦
    mul_nonneg (sub_nonneg.mpr (hle0 i)) (Nat.cast_nonneg _)
  have hgr0 : ∀ i : Fin Fl.len, 0 < i.val →
      Module.finrank F (grSub Fl.domFlag X i) = 0 := fun i hi ↦ by
    have hslt : 0 < Fl.slope i - Fl.slope i0 :=
      sub_pos.mpr (Fl.slope_lt_slope (Fin.mk_lt_mk.mpr hi))
    rcases mul_eq_zero.mp (le_antisymm
        ((Finset.single_le_sum hnonneg (Finset.mem_univ i)).trans hsum_zero)
        (hnonneg i (Finset.mem_univ i))) with h1 | h2
    · exact absurd h1 hslt.ne'
    · exact_mod_cast h2
  have hstab : ∀ k : ℕ, (hk : k < Fl.len + 1) → 1 ≤ k →
      X ⊓ Fl.domFlag ⟨k, hk⟩ = X ⊓ Fl.domFlag i1 := by
    intro k; induction k with
    | zero => intro _ h0; omega
    | succ k ih =>
        intro hk hk1; by_cases hk0 : k = 0
        · subst hk0; rfl
        · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
          have hklt : k < Fl.len := Nat.lt_of_succ_lt_succ hk
          let ik : Fin Fl.len := ⟨k, hklt⟩
          have hadd := finrank_grSub_add Fl.domFlag Fl.domFlag_strictMono.monotone X ik
          rw [hgr0 ik hkpos, zero_add] at hadd
          exact ((Submodule.eq_of_le_of_finrank_eq
            (inf_le_inf_left X
              (Fl.domFlag_strictMono.monotone ik.castSucc_le_succ)) hadd).symm).trans
            (ih (Nat.lt_succ_of_lt hklt) hkpos)
  have hlast_eq := hstab Fl.len (Nat.lt_succ_self Fl.len) (Fl.len_pos hU)
  rw [show (⟨Fl.len, Nat.lt_succ_self Fl.len⟩ : Fin (Fl.len + 1)) = Fin.last Fl.len from rfl,
    Fl.domFlag_last, inf_top_eq] at hlast_eq
  rw [hlast_eq]; exact inf_le_right

/-! #### Quotient and Restriction Constructions -/

private def restrictMatSpace (S : Submodule F (U →ₗ[F] W))
    (U₁ : Submodule F U) (W₁ : Submodule F W) (hW₁ : W₁ = matSpaceImage S U₁) :
    Submodule F (U₁ →ₗ[F] W₁) :=
  LinearMap.range
    ({ toFun := fun s : S ↦ s.1.restrict fun _ hx ↦ hW₁ ▸ apply_mem_matSpaceImage s.2 hx
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ by ext ⟨_, _⟩; rfl } : S →ₗ[F] (U₁ →ₗ[F] W₁))

private theorem isRatioBalanced_restrictMatSpace [FiniteDimensional F U]
    {S : Submodule F (U →ₗ[F] W)} {U₁ : Submodule F U} (hU₁ : U₁ ≠ ⊥)
    (hMin : IsMinimizer S U₁) (hW₁_pos : 0 < Module.finrank F (matSpaceImage S U₁)) :
    IsRatioBalanced (restrictMatSpace S U₁ (matSpaceImage S U₁) rfl) := by
  let W₁ := matSpaceImage S U₁
  have : Nontrivial U₁ := nontrivial_submodule_of_ne_bot hU₁
  have hminEq : minExpansion S = (Module.finrank F W₁ : ℝ) / (Module.finrank F U₁ : ℝ) :=
    ((isMinimizer_iff_ratio S hU₁).mp hMin).symm
  rw [isRatioBalanced_def]
  refine ⟨Module.finrank_pos_iff.mpr inferInstance, hW₁_pos, fun X' ↦ ?_⟩
  let X := X'.map U₁.subtype
  have hImg : (matSpaceImage (restrictMatSpace S U₁ W₁ rfl) X').map W₁.subtype =
      matSpaceImage S X := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]; intro y hy
      refine matSpaceImage_induction (P := fun z : W₁ ↦ z.1 ∈ matSpaceImage S X) (by simp)
        (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb) (fun _ _ ha ↦ Submodule.smul_mem _ _ ha)
        (fun r hr x' hx' ↦ by
          rw [restrictMatSpace, LinearMap.mem_range] at hr
          obtain ⟨s, rfl⟩ := hr; exact apply_mem_matSpaceImage s.2 ⟨x', hx', rfl⟩) hy
    · rw [matSpaceImage_def, iSup₂_le_iff]; intro s hs
      rw [Submodule.map_le_iff_le_comap]; rintro _ ⟨x', hx', rfl⟩
      let r : U₁ →ₗ[F] W₁ := s.restrict fun _ hx ↦ apply_mem_matSpaceImage hs hx
      have hr : r ∈ restrictMatSpace S U₁ W₁ rfl := by
        rw [restrictMatSpace, LinearMap.mem_range]; exact ⟨⟨s, hs⟩, rfl⟩
      exact ⟨r x', apply_mem_matSpaceImage hr hx', rfl⟩
  have hXfin : Module.finrank F X = Module.finrank F X' :=
    (Submodule.equivMapOfInjective U₁.subtype (Submodule.subtype_injective U₁) X').finrank_eq.symm
  have hWfin : Module.finrank F (matSpaceImage (restrictMatSpace S U₁ W₁ rfl) X') =
      Module.finrank F (matSpaceImage S X) := by
    rw [← hImg]
    exact (Submodule.equivMapOfInjective W₁.subtype (Submodule.subtype_injective W₁) _).finrank_eq
  rw [← hminEq, hWfin, ← hXfin]; exact minExpansion_mul_finrank_le S X

private def quotBlockMap {U₁ : Submodule F U} {W₁ : Submodule F W}
    (S : Submodule F (U →ₗ[F] W)) (hUW : matSpaceImage S U₁ ≤ W₁) :
    S →ₗ[F] ((U ⧸ U₁) →ₗ[F] (W ⧸ W₁)) where
  toFun s := Submodule.mapQ U₁ W₁ s.1 fun _ hu ↦ hUW (apply_mem_matSpaceImage s.2 hu)
  map_add' _ _ := by ext u; simp [Submodule.mapQ_apply]
  map_smul' _ _ := by ext u; simp [Submodule.mapQ_apply]

private def quotMatSpace {U₁ : Submodule F U} {W₁ : Submodule F W}
    (S : Submodule F (U →ₗ[F] W)) (hUW : matSpaceImage S U₁ ≤ W₁) :
    Submodule F ((U ⧸ U₁) →ₗ[F] (W ⧸ W₁)) :=
  LinearMap.range (quotBlockMap S hUW)

private theorem matSpaceImage_quotMatSpace {U₁ : Submodule F U} {W₁ : Submodule F W}
    (S : Submodule F (U →ₗ[F] W)) (hUW : matSpaceImage S U₁ ≤ W₁)
    (Xbar : Submodule F (U ⧸ U₁)) :
    (matSpaceImage S (Xbar.comap U₁.mkQ)).map W₁.mkQ =
      matSpaceImage (quotMatSpace S hUW) Xbar := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]; intro w hw
    refine matSpaceImage_induction
      (P := fun y ↦ W₁.mkQ y ∈ matSpaceImage (quotMatSpace S hUW) Xbar) (by simp)
      (fun a b ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c a ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha)
      (fun s hs x hx ↦ by
        let sbar := quotBlockMap S hUW ⟨s, hs⟩
        have hsbar : sbar ∈ quotMatSpace S hUW := ⟨⟨s, hs⟩, rfl⟩
        exact apply_mem_matSpaceImage hsbar hx) hw
  · rw [matSpaceImage_def, iSup₂_le_iff]; rintro _ ⟨⟨s, hs⟩, rfl⟩
    rw [Submodule.map_le_iff_le_comap]; rintro ⟨u⟩ hu
    exact ⟨s u, apply_mem_matSpaceImage hs hu, rfl⟩

private theorem comap_map_mkQ_eq {V : Type*} [AddCommGroup V] [Module F V]
    {K Z : Submodule F V} (hKZ : K ≤ Z) : (Z.map K.mkQ).comap K.mkQ = Z := by
  apply le_antisymm _ (fun z hz ↦ ⟨z, hz, rfl⟩)
  rintro z ⟨z', hz', heq⟩
  have hsub : K.mkQ (z - z') = 0 := by rw [map_sub, heq, sub_self]
  simpa [sub_add_cancel] using Z.add_mem (hKZ ((Submodule.Quotient.mk_eq_zero K).mp hsub)) hz'

private def comapBlockMapEquiv {V : Type*} [AddCommGroup V] [Module F V]
    {K : Submodule F V} {Abar Bbar : Submodule F (V ⧸ K)} (_hAB : Abar ≤ Bbar) :
    (↥(Bbar.comap K.mkQ) ⧸
        ((Abar.comap K.mkQ).comap (Bbar.comap K.mkQ).subtype :
          Submodule F ↥(Bbar.comap K.mkQ))) ≃ₗ[F]
      Bbar ⧸ (Abar.comap Bbar.subtype) := by
  let g0 : ↥(Bbar.comap K.mkQ) →ₗ[F] Bbar :=
    { toFun := fun b ↦ ⟨K.mkQ b.1, b.2⟩
      map_add' := fun _ _ ↦ by ext; simp [map_add]
      map_smul' := fun c b ↦ by ext; exact map_smul K.mkQ c b.1 }
  let f : ↥(Bbar.comap K.mkQ) →ₗ[F] Bbar ⧸ (Abar.comap Bbar.subtype) :=
    (Abar.comap Bbar.subtype).mkQ.comp g0
  have hker : LinearMap.ker f = (Abar.comap K.mkQ).comap (Bbar.comap K.mkQ).subtype := by
    ext b; simp [f, g0, Submodule.Quotient.mk_eq_zero]
  have hsurj : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]; rintro q _
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective K y; exact ⟨⟨b, hy⟩, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((LinearMap.quotKerEquivRange f).trans (LinearEquiv.ofTop _ hsurj))

private def blockQuotEquivMap {V V' : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V'] (e : V →ₗ[F] V')
    {A B : Submodule F V} {A' B' : Submodule F V'}
    (hA : A' = A.map e) (hB : B' = B.map e) (hker : ∀ x ∈ B, e x ∈ A' → x ∈ A) :
    (B ⧸ A.comap B.subtype) ≃ₗ[F] (B' ⧸ A'.comap B'.subtype) := by
  let g0 : B →ₗ[F] B' :=
    { toFun := fun b ↦ ⟨e b.1, hB ▸ ⟨b.1, b.2, rfl⟩⟩
      map_add' := fun _ _ ↦ by ext; simp [map_add]
      map_smul' := fun c b ↦ by ext; exact map_smul e c b.1 }
  let f : B →ₗ[F] B' ⧸ A'.comap B'.subtype := (A'.comap B'.subtype).mkQ.comp g0
  have hfker : LinearMap.ker f = A.comap B.subtype := by
    ext b; simp only [LinearMap.mem_ker, f, g0, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨hker b.1 b.2, fun hb ↦ by rw [hA]; exact ⟨b.1, hb, rfl⟩⟩
  have hfsurj : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]; rintro q _
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [hB] at hy; obtain ⟨b, hb, rfl⟩ := hy; exact ⟨⟨b, hb⟩, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hfker.symm).trans
    ((LinearMap.quotKerEquivRange f).trans (LinearEquiv.ofTop _ hfsurj))

private theorem blockQuotEquivMap_apply_mk {V V' : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V'] (e : V →ₗ[F] V')
    {A B : Submodule F V} {A' B' : Submodule F V'}
    (hA : A' = A.map e) (hB : B' = B.map e) (hker : ∀ x ∈ B, e x ∈ A' → x ∈ A) (b : B) :
    blockQuotEquivMap e hA hB hker (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk ⟨e b.1, hB ▸ ⟨b.1, b.2, rfl⟩⟩ := by
  simp [blockQuotEquivMap]

private theorem isRatioBalanced_of_map_equiv {U' W' : Type*} [AddCommGroup U'] [Module F U']
    [AddCommGroup W'] [Module F W']
    {S : Submodule F (U →ₗ[F] W)} {S' : Submodule F (U' →ₗ[F] W')}
    (eU : U ≃ₗ[F] U') (eW : W ≃ₗ[F] W')
    (hmap : S.map (eU.arrowCongr eW).toLinearMap = S') (hS' : IsRatioBalanced S') :
    IsRatioBalanced S := by
  have h : S' = S.map (eU.arrowCongr eW).toLinearMap := hmap.symm
  subst h
  have he := isRatioBalanced_congr eU.symm eW.symm hS'
  have hcomp : ∀ x ∈ S, (eU.symm.arrowCongr eW.symm) ((eU.arrowCongr eW) x) = x := fun x _ ↦ by
    ext u; simp
  have hid : (S.map (eU.arrowCongr eW).toLinearMap).map
      (eU.symm.arrowCongr eW.symm).toLinearMap = S := by
    ext f; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; rwa [hcomp s hs]
    · intro hf; exact ⟨(eU.arrowCongr eW) f, ⟨f, hf, rfl⟩, hcomp f hf⟩
  rwa [hid] at he

private def consSlopeFiltration
    {S : Submodule F (U →ₗ[F] W)} {U₁ : Submodule F U} {W₁ : Submodule F W}
    (hW₁ : W₁ = matSpaceImage S U₁)
    (hBal0 : IsRatioBalanced (restrictMatSpace S U₁ W₁ hW₁))
    (Fbar : SlopeFiltration (quotMatSpace S hW₁.ge)) (hFbar : 0 < Fbar.len)
    (hSlopeLt : (Module.finrank F W₁ : ℝ) / (Module.finrank F U₁ : ℝ) <
      Fbar.slope ⟨0, hFbar⟩) :
    SlopeFiltration S := by
  let domFlag : Fin (Fbar.len + 1 + 1) → Submodule F U :=
    Fin.cons ⊥ fun i ↦ (Fbar.domFlag i).comap U₁.mkQ
  let codFlag : Fin (Fbar.len + 1 + 1) → Submodule F W :=
    Fin.cons ⊥ fun i ↦ (Fbar.codFlag i).comap W₁.mkQ
  have hdom_strict : StrictMono domFlag := by
    rw [Fin.strictMono_iff_lt_succ]; refine Fin.cases ?_ fun j ↦ ?_
    · change ⊥ < (Fbar.domFlag 0).comap U₁.mkQ
      rw [Fbar.domFlag_zero, Submodule.comap_bot, Submodule.ker_mkQ]
      exact bot_lt_iff_ne_bot.mpr fun h ↦
        (by have := hBal0.finrank_domain_pos; rw [h, finrank_bot] at this; omega)
    · change (Fbar.domFlag j.castSucc).comap U₁.mkQ < (Fbar.domFlag j.succ).comap U₁.mkQ
      rw [Submodule.comap_lt_comap_iff_of_surjective (Submodule.mkQ_surjective U₁)]
      exact Fbar.domFlag_strictMono j.castSucc_lt_succ
  have hcod_strict : StrictMono codFlag := by
    rw [Fin.strictMono_iff_lt_succ]; refine Fin.cases ?_ fun j ↦ ?_
    · change ⊥ < (Fbar.codFlag 0).comap W₁.mkQ
      rw [Fbar.codFlag_zero, Submodule.comap_bot, Submodule.ker_mkQ]
      exact bot_lt_iff_ne_bot.mpr fun h ↦
        (by have := hBal0.finrank_codomain_pos; rw [h, finrank_bot] at this; omega)
    · change (Fbar.codFlag j.castSucc).comap W₁.mkQ < (Fbar.codFlag j.succ).comap W₁.mkQ
      rw [Submodule.comap_lt_comap_iff_of_surjective (Submodule.mkQ_surjective W₁)]
      exact Fbar.codFlag_strictMono j.castSucc_lt_succ
  have hcod_eq : ∀ i, codFlag i = matSpaceImage S (domFlag i) :=
    Fin.cases (by simp [codFlag, domFlag]) fun i ↦ by
      change (Fbar.codFlag i).comap W₁.mkQ = matSpaceImage S ((Fbar.domFlag i).comap U₁.mkQ)
      have hW1_sub : W₁ ≤ matSpaceImage S ((Fbar.domFlag i).comap U₁.mkQ) :=
        calc W₁ = matSpaceImage S U₁ := hW₁
        _ ≤ _ := matSpaceImage_mono (fun u hu ↦ by simp [(Submodule.Quotient.mk_eq_zero _).mpr hu])
      have hmap :
          (matSpaceImage S ((Fbar.domFlag i).comap U₁.mkQ)).map W₁.mkQ = Fbar.codFlag i := by
        rw [matSpaceImage_quotMatSpace S hW₁.ge, ← Fbar.codFlag_eq i]
      rw [← hmap, comap_map_mkQ_eq hW1_sub]
  have hdom0 : (domFlag (Fin.castSucc (0 : Fin (Fbar.len + 1)))).comap
      (domFlag (Fin.succ 0)).subtype = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
      rw [Submodule.mem_comap,
        show domFlag (Fin.castSucc (0 : Fin (Fbar.len + 1))) = ⊥ from rfl] at hx
      exact Subtype.ext hx
  have hcod0 : (codFlag (Fin.castSucc (0 : Fin (Fbar.len + 1)))).comap
      (codFlag (Fin.succ 0)).subtype = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun y hy ↦ by
      rw [Submodule.mem_comap,
        show codFlag (Fin.castSucc (0 : Fin (Fbar.len + 1))) = ⊥ from rfl] at hy
      exact Subtype.ext hy
  let eDom0 : blockQuot domFlag 0 ≃ₗ[F] U₁ :=
    (Submodule.quotEquivOfEqBot _ hdom0).trans (LinearEquiv.ofEq _ _ (by
      change domFlag (Fin.succ 0) = U₁; simp [domFlag, Fbar.domFlag_zero, Submodule.comap_bot]))
  let eCod0 : blockQuot codFlag 0 ≃ₗ[F] W₁ :=
    (Submodule.quotEquivOfEqBot _ hcod0).trans (LinearEquiv.ofEq _ _ (by
      change codFlag (Fin.succ 0) = W₁; simp [codFlag, Fbar.codFlag_zero, Submodule.comap_bot]))
  let eDomSucc : ∀ j : Fin Fbar.len, blockQuot domFlag j.succ ≃ₗ[F] Fbar.blockDom j := fun j ↦
    comapBlockMapEquiv (Fbar.domFlag_strictMono.monotone j.castSucc_le_succ)
  let eCodSucc : ∀ j : Fin Fbar.len, blockQuot codFlag j.succ ≃ₗ[F] Fbar.blockCod j := fun j ↦
    comapBlockMapEquiv (Fbar.codFlag_strictMono.monotone j.castSucc_le_succ)
  have hdiag0 :
      (diagBlock S domFlag codFlag hcod_eq 0).map (eDom0.arrowCongr eCod0).toLinearMap =
        restrictMatSpace S U₁ W₁ hW₁ := by
    have he0 : ∀ (u : U) (hu : u ∈ U₁), eDom0.symm ⟨u, hu⟩ = Submodule.Quotient.mk ⟨u, by
        change u ∈ domFlag 1; rw [show (1 : Fin (Fbar.len + 2)) = Fin.succ 0 from rfl]
        simpa [domFlag, Fbar.domFlag_zero, Submodule.comap_bot] using hu⟩ := fun _ _ ↦ rfl
    ext t; simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_diagBlock_iff]
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; rw [restrictMatSpace, LinearMap.mem_range]
      refine ⟨s, ?_⟩; ext ⟨u, hu⟩
      simp only [LinearEquiv.arrowCongr_apply, he0 u hu, blockMapHom_apply_mk]; rfl
    · intro ht; rw [restrictMatSpace, LinearMap.mem_range] at ht; obtain ⟨s, rfl⟩ := ht
      refine ⟨blockMapHom S domFlag codFlag hcod_eq 0 s, ⟨s, rfl⟩, ?_⟩
      ext ⟨u, hu⟩; simp only [LinearEquiv.arrowCongr_apply, he0 u hu, blockMapHom_apply_mk]; rfl
  have hdiagSucc : ∀ j : Fin Fbar.len,
      (diagBlock S domFlag codFlag hcod_eq j.succ).map
          ((eDomSucc j).arrowCongr (eCodSucc j)).toLinearMap = Fbar.diagBlockOf j := by
    intro j
    have hej : ∀ (u : U) (hu : U₁.mkQ u ∈ Fbar.domFlag j.succ),
        (eDomSucc j).symm (Submodule.Quotient.mk ⟨U₁.mkQ u, hu⟩) =
          Submodule.Quotient.mk ⟨u, hu⟩ := fun u hu ↦ by
      apply (eDomSucc j).injective; rw [(eDomSucc j).apply_symm_apply]; rfl
    ext t; simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_diagBlock_iff,
      SlopeFiltration.diagBlockOf, quotMatSpace]
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      refine ⟨⟨quotBlockMap S hW₁.ge s, ⟨s, rfl⟩⟩, ?_⟩
      ext ⟨⟨u⟩, hu⟩
      change _ = (eCodSucc j) (blockMapHom S domFlag codFlag hcod_eq j.succ s
        ((eDomSucc j).symm (Submodule.Quotient.mk ⟨U₁.mkQ u, hu⟩)))
      rw [hej u hu, blockMapHom_apply_mk]; rfl
    · rintro ⟨⟨_, ⟨s, rfl⟩⟩, rfl⟩
      refine ⟨blockMapHom S domFlag codFlag hcod_eq j.succ s, ⟨s, rfl⟩, ?_⟩
      ext ⟨⟨u⟩, hu⟩
      change (eCodSucc j) (blockMapHom S domFlag codFlag hcod_eq j.succ s
        ((eDomSucc j).symm (Submodule.Quotient.mk ⟨U₁.mkQ u, hu⟩))) = _
      rw [hej u hu, blockMapHom_apply_mk]; rfl
  refine
    { len := Fbar.len + 1, domFlag := domFlag, codFlag := codFlag,
      domFlag_strictMono := hdom_strict, domFlag_zero := rfl,
      domFlag_last := by
        rw [show Fin.last (Fbar.len + 1) = (Fin.last Fbar.len).succ from rfl]
        simp [domFlag, Fbar.domFlag_last]
      codFlag_eq := hcod_eq, codFlag_strictMono := hcod_strict, codFlag_zero := rfl,
      codFlag_last := by
        rw [show Fin.last (Fbar.len + 1) = (Fin.last Fbar.len).succ from rfl]
        simp [codFlag, Fbar.codFlag_last]
      diagBlock_balanced := Fin.cases
        (isRatioBalanced_of_map_equiv eDom0 eCod0 hdiag0 hBal0)
        fun j ↦ isRatioBalanced_of_map_equiv (eDomSucc j) (eCodSucc j) (hdiagSucc j)
          (Fbar.diagBlock_balanced j)
      slopes_strictMono := by
        rw [Fin.strictMono_iff_lt_succ]; intro i
        by_cases hi0 : i.val = 0
        · have hi : i = ⟨0, hFbar⟩ := Fin.ext hi0; rw [hi]
          let i0 : Fin Fbar.len := ⟨0, hFbar⟩
          change (Module.finrank F (blockQuot codFlag 0) : ℝ) /
              (Module.finrank F (blockQuot domFlag 0) : ℝ) <
            (Module.finrank F (blockQuot codFlag i0.succ) : ℝ) /
              (Module.finrank F (blockQuot domFlag i0.succ) : ℝ)
          rw [eDom0.finrank_eq, eCod0.finrank_eq,
            (eDomSucc i0).finrank_eq, (eCodSucc i0).finrank_eq]
          exact hSlopeLt
        · let j : Fin (Fbar.len - 1) := ⟨i.val - 1, by omega⟩
          let j0 : Fin Fbar.len := ⟨j.val, by omega⟩
          let j1 : Fin Fbar.len := ⟨j.val + 1, by omega⟩
          have hj1 : i.castSucc = j0.succ := Fin.ext (by simp [j0, j]; omega)
          have hj2 : i.succ = j1.succ := Fin.ext (by simp [j1, j]; omega)
          change (Module.finrank F (blockQuot codFlag i.castSucc) : ℝ) /
              (Module.finrank F (blockQuot domFlag i.castSucc) : ℝ) <
            (Module.finrank F (blockQuot codFlag i.succ) : ℝ) /
              (Module.finrank F (blockQuot domFlag i.succ) : ℝ)
          rw [hj1, hj2, (eDomSucc j0).finrank_eq, (eCodSucc j0).finrank_eq,
            (eDomSucc j1).finrank_eq, (eCodSucc j1).finrank_eq]
          exact Fbar.slope_lt_slope (Fin.lt_def.mpr (by simp [j0, j1])) }

private def tailSlopeFiltration
    {S : Submodule F (U →ₗ[F] W)} (Fl : SlopeFiltration S) (h1 : 1 < Fl.len) :
    let i1 : Fin (Fl.len + 1) := ⟨1, Nat.lt_succ_of_lt h1⟩
    SlopeFiltration (quotMatSpace S (Fl.codFlag_eq i1).ge) := by
  intro i1
  let U₁ := Fl.domFlag i1; let W₁ := Fl.codFlag i1
  have hUW : matSpaceImage S U₁ ≤ W₁ := (Fl.codFlag_eq i1).ge
  let idx : Fin (Fl.len - 1 + 1) → Fin (Fl.len + 1) := fun j ↦ ⟨j.val + 1, by omega⟩
  let bidx : Fin (Fl.len - 1) → Fin Fl.len := fun j ↦ ⟨j.val + 1, by omega⟩
  let domFlag : Fin (Fl.len - 1 + 1) → Submodule F (U ⧸ U₁) :=
    fun j ↦ (Fl.domFlag (idx j)).map U₁.mkQ
  let codFlag : Fin (Fl.len - 1 + 1) → Submodule F (W ⧸ W₁) :=
    fun j ↦ (Fl.codFlag (idx j)).map W₁.mkQ
  have hU1le : ∀ j, U₁ ≤ Fl.domFlag (idx j) := fun j ↦
    Fl.domFlag_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_add_left 1 j.val))
  have hW1le : ∀ j, W₁ ≤ Fl.codFlag (idx j) := fun j ↦
    Fl.codFlag_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_add_left 1 j.val))
  have hcod_eq : ∀ j, codFlag j = matSpaceImage (quotMatSpace S hUW) (domFlag j) := fun j ↦ by
    change (Fl.codFlag (idx j)).map W₁.mkQ =
      matSpaceImage (quotMatSpace S hUW) ((Fl.domFlag (idx j)).map U₁.mkQ)
    rw [← matSpaceImage_quotMatSpace S hUW, comap_map_mkQ_eq (hU1le j), ← Fl.codFlag_eq (idx j)]
  have hbcast : ∀ j : Fin (Fl.len - 1), (bidx j).castSucc = idx j.castSucc := fun _ ↦ Fin.ext rfl
  have hbsucc : ∀ j : Fin (Fl.len - 1), (bidx j).succ = idx j.succ := fun _ ↦ Fin.ext rfl
  let eDom : ∀ j : Fin (Fl.len - 1), Fl.blockDom (bidx j) ≃ₗ[F] blockQuot domFlag j := fun j ↦
    blockQuotEquivMap U₁.mkQ (congrArg (fun k ↦ (Fl.domFlag k).map U₁.mkQ) (hbcast j))
      (congrArg (fun k ↦ (Fl.domFlag k).map U₁.mkQ) (hbsucc j))
      fun x _ ⟨a, ha, haeq⟩ ↦ by
        rw [← hbcast j] at ha
        have hxa : x - a ∈ U₁ := (Submodule.Quotient.mk_eq_zero _).mp
          (show U₁.mkQ (x - a) = 0 from by rw [map_sub, haeq, sub_self])
        have hxs : x = (x - a) + a := (sub_add_cancel x a).symm
        rw [hxs]
        exact (Fl.domFlag (bidx j).castSucc).add_mem ((hbcast j ▸ hU1le j.castSucc) hxa) ha
  let eCod : ∀ j : Fin (Fl.len - 1), Fl.blockCod (bidx j) ≃ₗ[F] blockQuot codFlag j := fun j ↦
    blockQuotEquivMap W₁.mkQ (congrArg (fun k ↦ (Fl.codFlag k).map W₁.mkQ) (hbcast j))
      (congrArg (fun k ↦ (Fl.codFlag k).map W₁.mkQ) (hbsucc j))
      fun y _ ⟨a, ha, haeq⟩ ↦ by
        rw [← hbcast j] at ha
        have hya : y - a ∈ W₁ := (Submodule.Quotient.mk_eq_zero _).mp
          (show W₁.mkQ (y - a) = 0 from by rw [map_sub, haeq, sub_self])
        have hys : y = (y - a) + a := (sub_add_cancel y a).symm
        rw [hys]
        exact (Fl.codFlag (bidx j).castSucc).add_mem ((hbcast j ▸ hW1le j.castSucc) hya) ha
  have hdiag : ∀ j : Fin (Fl.len - 1),
      (Fl.diagBlockOf (bidx j)).map ((eDom j).arrowCongr (eCod j)).toLinearMap =
        diagBlock (quotMatSpace S hUW) domFlag codFlag hcod_eq j := by
    intro j; ext t
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, SlopeFiltration.diagBlockOf,
      mem_diagBlock_iff, quotMatSpace]
    have hpre : ∀ (u : U) (hmem : U₁.mkQ u ∈ domFlag j.succ),
        ∃ u_pre, ∃ hupre : u_pre ∈ Fl.domFlag (bidx j).succ,
          (eDom j).symm (Submodule.Quotient.mk ⟨U₁.mkQ u, hmem⟩) =
            Submodule.Quotient.mk ⟨u_pre, hupre⟩ ∧ U₁.mkQ u_pre = U₁.mkQ u := by
      intro u hmem; obtain ⟨u_pre, hupre, hupre_eq⟩ := Submodule.mem_map.mp hmem
      refine ⟨u_pre, hbsucc j ▸ hupre, ?_, hupre_eq⟩
      apply (eDom j).injective; rw [(eDom j).apply_symm_apply, blockQuotEquivMap_apply_mk]
      exact congrArg Submodule.Quotient.mk (Subtype.ext hupre_eq.symm :
        (⟨U₁.mkQ u, hmem⟩ : domFlag j.succ) = ⟨U₁.mkQ u_pre, ⟨u_pre, hupre, rfl⟩⟩)
    have hsu_eq : ∀ (s : S) (u u_pre : U), U₁.mkQ u_pre = U₁.mkQ u →
        W₁.mkQ (s.1 u_pre) = W₁.mkQ (s.1 u) := fun s u u_pre heq ↦ by
      rw [← sub_eq_zero, ← map_sub, ← map_sub]
      exact (Submodule.Quotient.mk_eq_zero W₁).mpr (hUW (apply_mem_matSpaceImage s.2
        ((Submodule.Quotient.mk_eq_zero U₁).mp
          (show U₁.mkQ (u_pre - u) = 0 from by rw [map_sub, heq, sub_self]))))
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      refine ⟨⟨quotBlockMap S hUW s, ⟨s, rfl⟩⟩, LinearMap.ext fun q ↦ ?_⟩
      obtain ⟨⟨uq, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ uq
      obtain ⟨u_pre, hupre, hsymm, heq⟩ := hpre u hu
      change blockMapHom (quotMatSpace S hUW) domFlag codFlag hcod_eq j
          ⟨quotBlockMap S hUW s, ⟨s, rfl⟩⟩ (Submodule.Quotient.mk ⟨U₁.mkQ u, hu⟩) =
        (eCod j) (blockMapHom S Fl.domFlag Fl.codFlag Fl.codFlag_eq (bidx j) s
          ((eDom j).symm (Submodule.Quotient.mk ⟨U₁.mkQ u, hu⟩)))
      rw [blockMapHom_apply_mk, hsymm, blockMapHom_apply_mk, blockQuotEquivMap_apply_mk]
      exact congrArg (Submodule.Quotient.mk : codFlag j.succ → blockQuot codFlag j)
        (Subtype.ext (by simp only [quotBlockMap, LinearMap.coe_mk, AddHom.coe_mk]
                         exact (hsu_eq s u u_pre heq).symm))
    · rintro ⟨⟨_, ⟨s, rfl⟩⟩, rfl⟩
      refine ⟨blockMapHom S Fl.domFlag Fl.codFlag Fl.codFlag_eq (bidx j) s, ⟨s, rfl⟩,
        LinearMap.ext fun q ↦ ?_⟩
      obtain ⟨⟨uq, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ uq
      obtain ⟨u_pre, hupre, hsymm, heq⟩ := hpre u hu
      change (eCod j) (blockMapHom S Fl.domFlag Fl.codFlag Fl.codFlag_eq (bidx j) s
          ((eDom j).symm (Submodule.Quotient.mk ⟨U₁.mkQ u, hu⟩))) =
        blockMapHom (quotMatSpace S hUW) domFlag codFlag hcod_eq j
          ⟨quotBlockMap S hUW s, ⟨s, rfl⟩⟩ (Submodule.Quotient.mk ⟨U₁.mkQ u, hu⟩)
      rw [blockMapHom_apply_mk, hsymm, blockMapHom_apply_mk, blockQuotEquivMap_apply_mk]
      exact congrArg (Submodule.Quotient.mk : codFlag j.succ → blockQuot codFlag j)
        (Subtype.ext (by simp only [quotBlockMap, LinearMap.coe_mk, AddHom.coe_mk]
                         exact hsu_eq s u u_pre heq))
  have hdom_strict : StrictMono domFlag := fun a b hab ↦ by
    have hlt := Fl.domFlag_strictMono
      (show idx a < idx b from Fin.lt_def.mpr (Nat.add_lt_add_right (Fin.lt_def.mp hab) 1))
    refine lt_of_le_of_ne (Submodule.map_mono hlt.le) fun heq ↦ hlt.ne ?_
    have := congrArg (Submodule.comap U₁.mkQ) heq
    rwa [comap_map_mkQ_eq (hU1le a), comap_map_mkQ_eq (hU1le b)] at this
  have hcod_strict : StrictMono codFlag := fun a b hab ↦ by
    have hlt := Fl.codFlag_strictMono
      (show idx a < idx b from Fin.lt_def.mpr (Nat.add_lt_add_right (Fin.lt_def.mp hab) 1))
    refine lt_of_le_of_ne (Submodule.map_mono hlt.le) fun heq ↦ hlt.ne ?_
    have := congrArg (Submodule.comap W₁.mkQ) heq
    rwa [comap_map_mkQ_eq (hW1le a), comap_map_mkQ_eq (hW1le b)] at this
  exact
    { len := Fl.len - 1, domFlag := domFlag, codFlag := codFlag,
      domFlag_strictMono := hdom_strict,
      domFlag_zero := (Submodule.eq_bot_iff _).mpr
        (by rintro _ ⟨u, hu, rfl⟩; exact (Submodule.Quotient.mk_eq_zero _).mpr hu),
      domFlag_last := by
        have : idx (Fin.last (Fl.len - 1)) = Fin.last Fl.len := Fin.ext (by simp [idx]; omega)
        simp [domFlag, this, Fl.domFlag_last, Submodule.map_top, Submodule.range_mkQ]
      codFlag_eq := hcod_eq, codFlag_strictMono := hcod_strict,
      codFlag_zero := (Submodule.eq_bot_iff _).mpr
        (by rintro _ ⟨w, hw, rfl⟩; exact (Submodule.Quotient.mk_eq_zero _).mpr hw),
      codFlag_last := by
        have : idx (Fin.last (Fl.len - 1)) = Fin.last Fl.len := Fin.ext (by simp [idx]; omega)
        simp [codFlag, this, Fl.codFlag_last, Submodule.map_top, Submodule.range_mkQ]
      diagBlock_balanced := fun j ↦
        hdiag j ▸ isRatioBalanced_congr (eDom j) (eCod j) (Fl.diagBlock_balanced (bidx j))
      slopes_strictMono := fun a b hab ↦ by
        change (Module.finrank F (blockQuot codFlag a) : ℝ) /
            (Module.finrank F (blockQuot domFlag a) : ℝ) <
          (Module.finrank F (blockQuot codFlag b) : ℝ) /
            (Module.finrank F (blockQuot domFlag b) : ℝ)
        rw [← (eDom a).finrank_eq, ← (eCod a).finrank_eq,
          ← (eDom b).finrank_eq, ← (eCod b).finrank_eq]
        exact Fl.slope_lt_slope (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right (Fin.lt_def.mp hab) 1)) }

/-- Transport a slope filtration along domain and codomain linear equivalences. -/
def SlopeFiltration.mapEquiv {U' W' : Type*} [AddCommGroup U'] [Module F U']
    [AddCommGroup W'] [Module F W'] (eU : U ≃ₗ[F] U') (eW : W ≃ₗ[F] W')
    {S : Submodule F (U →ₗ[F] W)} (Fl : SlopeFiltration S) :
    SlopeFiltration (S.map (eU.arrowCongr eW).toLinearMap) := by
  let domFlag : Fin (Fl.len + 1) → Submodule F U' := fun i ↦ (Fl.domFlag i).map eU.toLinearMap
  let codFlag : Fin (Fl.len + 1) → Submodule F W' := fun i ↦ (Fl.codFlag i).map eW.toLinearMap
  have hcod_eq : ∀ i, codFlag i =
      matSpaceImage (S.map (eU.arrowCongr eW).toLinearMap) (domFlag i) := fun i ↦ by
    dsimp [codFlag, domFlag]; rw [matSpaceImage_congr eU eW S, ← Fl.codFlag_eq i]
  let eDom : ∀ i : Fin Fl.len, Fl.blockDom i ≃ₗ[F] blockQuot domFlag i := fun i ↦
    blockQuotEquivMap eU.toLinearMap rfl rfl fun x _ ⟨a, ha, heq⟩ ↦ eU.injective heq ▸ ha
  let eCod : ∀ i : Fin Fl.len, Fl.blockCod i ≃ₗ[F] blockQuot codFlag i := fun i ↦
    blockQuotEquivMap eW.toLinearMap rfl rfl fun y _ ⟨a, ha, heq⟩ ↦ eW.injective heq ▸ ha
  have hdiag : ∀ i : Fin Fl.len,
      (Fl.diagBlockOf i).map ((eDom i).arrowCongr (eCod i)).toLinearMap =
        diagBlock (S.map (eU.arrowCongr eW).toLinearMap) domFlag codFlag hcod_eq i := by
    intro i; ext t
    simp only [Submodule.mem_map, LinearEquiv.coe_coe,
      SlopeFiltration.diagBlockOf, mem_diagBlock_iff]
    have hpre : ∀ (u : U) (hu : u ∈ Fl.domFlag i.succ),
        (eDom i).symm (Submodule.Quotient.mk ⟨eU u, ⟨u, hu, rfl⟩⟩) =
          Submodule.Quotient.mk ⟨u, hu⟩ := fun u hu ↦ by
      apply (eDom i).injective; rw [(eDom i).apply_symm_apply, blockQuotEquivMap_apply_mk]; rfl
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      refine ⟨⟨eU.arrowCongr eW s.1, ⟨s.1, s.2, rfl⟩⟩, ?_⟩
      ext ⟨_, ⟨u, hu, rfl⟩⟩
      change _ = (eCod i) (blockMapHom S Fl.domFlag Fl.codFlag Fl.codFlag_eq i s
        ((eDom i).symm (Submodule.Quotient.mk ⟨eU u, ⟨u, hu, rfl⟩⟩)))
      simp [eCod, hpre u hu, blockMapHom_apply_mk, blockQuotEquivMap_apply_mk,
        LinearEquiv.arrowCongr_apply]
    · rintro ⟨⟨_, ⟨s, hs, rfl⟩⟩, rfl⟩
      refine ⟨blockMapHom S Fl.domFlag Fl.codFlag Fl.codFlag_eq i ⟨s, hs⟩, ⟨⟨s, hs⟩, rfl⟩, ?_⟩
      ext ⟨_, ⟨u, hu, rfl⟩⟩
      change (eCod i) (blockMapHom S Fl.domFlag Fl.codFlag Fl.codFlag_eq i ⟨s, hs⟩
        ((eDom i).symm (Submodule.Quotient.mk ⟨eU u, ⟨u, hu, rfl⟩⟩))) = _
      simp [eCod, hpre u hu, blockMapHom_apply_mk, blockQuotEquivMap_apply_mk,
        LinearEquiv.arrowCongr_apply]
  exact
    { len := Fl.len, domFlag := domFlag, codFlag := codFlag,
      domFlag_strictMono := fun _ _ hab ↦
        Submodule.map_strictMono_of_injective eU.injective (Fl.domFlag_strictMono hab),
      domFlag_zero := by simp [domFlag, Fl.domFlag_zero],
      domFlag_last := by simp [domFlag, Fl.domFlag_last, Submodule.map_top, LinearEquiv.range],
      codFlag_eq := hcod_eq,
      codFlag_strictMono := fun _ _ hab ↦
        Submodule.map_strictMono_of_injective eW.injective (Fl.codFlag_strictMono hab),
      codFlag_zero := by simp [codFlag, Fl.codFlag_zero],
      codFlag_last := by simp [codFlag, Fl.codFlag_last, Submodule.map_top, LinearEquiv.range],
      diagBlock_balanced := fun i ↦
        hdiag i ▸ isRatioBalanced_congr (eDom i) (eCod i) (Fl.diagBlock_balanced i),
      slopes_strictMono := fun a b hab ↦ by
        change (Module.finrank F (blockQuot codFlag a) : ℝ) /
            (Module.finrank F (blockQuot domFlag a) : ℝ) <
          (Module.finrank F (blockQuot codFlag b) : ℝ) /
            (Module.finrank F (blockQuot domFlag b) : ℝ)
        rw [← (eDom a).finrank_eq, ← (eCod a).finrank_eq,
          ← (eDom b).finrank_eq, ← (eCod b).finrank_eq]
        exact Fl.slope_lt_slope hab }

@[simp]
theorem mapEquiv_len {U' W' : Type*} [AddCommGroup U'] [Module F U']
    [AddCommGroup W'] [Module F W'] (eU : U ≃ₗ[F] U') (eW : W ≃ₗ[F] W')
    {S : Submodule F (U →ₗ[F] W)} (Fl : SlopeFiltration S) :
    (Fl.mapEquiv eU eW).len = Fl.len := by rfl

theorem mapEquiv_domFlag_val {U' W' : Type*} [AddCommGroup U'] [Module F U']
    [AddCommGroup W'] [Module F W'] (eU : U ≃ₗ[F] U') (eW : W ≃ₗ[F] W')
    {S : Submodule F (U →ₗ[F] W)} (Fl : SlopeFiltration S)
    (i : Fin ((Fl.mapEquiv eU eW).len + 1)) (j : Fin (Fl.len + 1)) (hij : i.val = j.val) :
    (Fl.mapEquiv eU eW).domFlag i = (Fl.domFlag j).map eU.toLinearMap := by
  have hi : i = Fin.cast (congrArg (· + 1) (mapEquiv_len eU eW Fl).symm) j :=
    Fin.ext (by simp [hij])
  subst hi; rfl

theorem mapEquiv_codFlag_val {U' W' : Type*} [AddCommGroup U'] [Module F U']
    [AddCommGroup W'] [Module F W'] (eU : U ≃ₗ[F] U') (eW : W ≃ₗ[F] W')
    {S : Submodule F (U →ₗ[F] W)} (Fl : SlopeFiltration S)
    (i : Fin ((Fl.mapEquiv eU eW).len + 1)) (j : Fin (Fl.len + 1)) (hij : i.val = j.val) :
    (Fl.mapEquiv eU eW).codFlag i = (Fl.codFlag j).map eW.toLinearMap := by
  have hi : i = Fin.cast (congrArg (· + 1) (mapEquiv_len eU eW Fl).symm) j :=
    Fin.ext (by simp [hij])
  subst hi; rfl

/-- Transport a slope filtration across an equality of matrix subspaces. -/
def SlopeFiltration.castSubmodule {S₁ S₂ : Submodule F (U →ₗ[F] W)}
    (hS : S₁ = S₂) (Fl : SlopeFiltration S₁) : SlopeFiltration S₂ := hS ▸ Fl

private theorem castSubmodule_domFlag {S₁ S₂ : Submodule F (U →ₗ[F] W)}
    (hS : S₁ = S₂) (Fl : SlopeFiltration S₁) (i : Fin ((Fl.castSubmodule hS).len + 1)) :
    (Fl.castSubmodule hS).domFlag i = Fl.domFlag (Fin.cast (by subst hS; rfl) i) := by
  subst hS; rfl

private theorem castSubmodule_codFlag {S₁ S₂ : Submodule F (U →ₗ[F] W)}
    (hS : S₁ = S₂) (Fl : SlopeFiltration S₁) (i : Fin ((Fl.castSubmodule hS).len + 1)) :
    (Fl.castSubmodule hS).codFlag i = Fl.codFlag (Fin.cast (by subst hS; rfl) i) := by
  subst hS; rfl

theorem castSubmodule_domFlag_val {S₁ S₂ : Submodule F (U →ₗ[F] W)}
    (hS : S₁ = S₂) (Fl : SlopeFiltration S₁) (i : Fin ((Fl.castSubmodule hS).len + 1))
    (j : Fin (Fl.len + 1)) (hij : i.val = j.val) :
    (Fl.castSubmodule hS).domFlag i = Fl.domFlag j := by
  subst hS; exact congrArg Fl.domFlag (Fin.ext hij)

theorem castSubmodule_codFlag_val {S₁ S₂ : Submodule F (U →ₗ[F] W)}
    (hS : S₁ = S₂) (Fl : SlopeFiltration S₁) (i : Fin ((Fl.castSubmodule hS).len + 1))
    (j : Fin (Fl.len + 1)) (hij : i.val = j.val) :
    (Fl.castSubmodule hS).codFlag i = Fl.codFlag j := by
  subst hS; exact congrArg Fl.codFlag (Fin.ext hij)

theorem castSubmodule_len {S₁ S₂ : Submodule F (U →ₗ[F] W)}
    (hS : S₁ = S₂) (Fl : SlopeFiltration S₁) : (Fl.castSubmodule hS).len = Fl.len := by
  subst hS; rfl

private noncomputable def buildSlopeFiltration :
    ∀ (n : ℕ) {U W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
      [FiniteDimensional F U] [FiniteDimensional F W] (S : Submodule F (U →ₗ[F] W)),
      Module.finrank F U = n → 0 < n → 0 < Module.finrank F W → HasFullSupport S →
      SlopeFiltration S := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
      intro U W _ _ _ _ _ _ S hn hnpos hWpos hFull
      have hU : 0 < Module.finrank F U := hn.symm ▸ hnpos
      have hStop : matSpaceImage S ⊤ = ⊤ := ((hasFullSupport_iff S).mp hFull).2
      let hEx := exists_largest_minimizer S hU
      let U₁ := Classical.choose hEx
      have hU1spec := Classical.choose_spec hEx
      have hU1min := hU1spec.1; have hU1ne := hU1spec.2.1; have hU1max := hU1spec.2.2
      let W₁ := matSpaceImage S U₁
      have hW1ne : W₁ ≠ ⊥ := fun hbot ↦ hU1ne ((Submodule.eq_bot_iff _).mpr fun u hu ↦
        (hasFullSupport_iff S).mp hFull |>.1 u fun s hs ↦ by
          have h : s u ∈ W₁ := apply_mem_matSpaceImage hs hu; rwa [hbot, Submodule.mem_bot] at h)
      have : Nontrivial W₁ := nontrivial_submodule_of_ne_bot hW1ne
      have hW1pos : 0 < Module.finrank F W₁ := Module.finrank_pos_iff.mpr inferInstance
      have hBal0 : IsRatioBalanced (restrictMatSpace S U₁ W₁ rfl) :=
        isRatioBalanced_restrictMatSpace hU1ne hU1min hW1pos
      by_cases hU1top : U₁ = ⊤
      · let domFlag : Fin 2 → Submodule F U := ![⊥, ⊤]
        let codFlag : Fin 2 → Submodule F W := ![⊥, ⊤]
        have hcod : ∀ i, codFlag i = matSpaceImage S (domFlag i) :=
          Fin.cases (by simp [codFlag, domFlag])
            (Fin.cases (by simp [codFlag, domFlag, hStop]) fun i ↦ Fin.elim0 i)
        have hdom0 :
            (domFlag (Fin.castSucc (0 : Fin 1))).comap (domFlag (Fin.succ 0)).subtype = ⊥ :=
          (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
            rw [Submodule.mem_comap, show domFlag (Fin.castSucc (0 : Fin 1)) = ⊥ from rfl] at hx
            exact Subtype.ext hx
        have hcod0 :
            (codFlag (Fin.castSucc (0 : Fin 1))).comap (codFlag (Fin.succ 0)).subtype = ⊥ :=
          (Submodule.eq_bot_iff _).mpr fun y hy ↦ by
            rw [Submodule.mem_comap, show codFlag (Fin.castSucc (0 : Fin 1)) = ⊥ from rfl] at hy
            exact Subtype.ext hy
        let eDom : blockQuot domFlag 0 ≃ₗ[F] U :=
          (Submodule.quotEquivOfEqBot _ hdom0).trans Submodule.topEquiv
        let eCod : blockQuot codFlag 0 ≃ₗ[F] W :=
          (Submodule.quotEquivOfEqBot _ hcod0).trans Submodule.topEquiv
        have hbal : ∀ i : Fin 1, IsRatioBalanced (diagBlock S domFlag codFlag hcod i) := fun i ↦ by
          rw [Fin.eq_zero i, isRatioBalanced_def]
          refine ⟨eDom.finrank_eq.symm ▸ hU, eCod.finrank_eq.symm ▸ hWpos, fun X' ↦ ?_⟩
          let X := X'.map eDom.toLinearMap
          have hImg : (matSpaceImage (diagBlock S domFlag codFlag hcod 0) X').map eCod.toLinearMap =
              matSpaceImage S X := by
            apply le_antisymm
            · rw [Submodule.map_le_iff_le_comap]; intro y hy
              refine matSpaceImage_induction (P := fun z ↦ eCod z ∈ matSpaceImage S X) (by simp)
                (fun a b ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
                (fun c a ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha)
                (fun t ht x' hx' ↦ by
                  obtain ⟨s, rfl⟩ := ht
                  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x'
                  exact apply_mem_matSpaceImage s.2 ⟨_, hx', rfl⟩) hy
            · rw [matSpaceImage_def, iSup₂_le_iff]; intro s hs
              rw [Submodule.map_le_iff_le_comap]; rintro _ ⟨x', hx', rfl⟩
              obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x'
              exact ⟨blockMapHom S domFlag codFlag hcod 0 ⟨s, hs⟩ (Submodule.Quotient.mk x),
                apply_mem_matSpaceImage (⟨⟨s, hs⟩, rfl⟩ :
                  _ ∈ diagBlock S domFlag codFlag hcod 0) hx', rfl⟩
          have hminTop : minExpansion S = (Module.finrank F W : ℝ) / (Module.finrank F U : ℝ) := by
            have h := (isMinimizer_iff_ratio S hU1ne).mp hU1min
            change (Module.finrank F (matSpaceImage S U₁) : ℝ) / (Module.finrank F U₁ : ℝ) =
              minExpansion S at h
            rw [hU1top, hStop, finrank_top, finrank_top] at h
            exact h.symm
          rw [eDom.finrank_eq, eCod.finrank_eq, ← hminTop,
            (eCod.submoduleMap _).finrank_eq, hImg, (eDom.submoduleMap X').finrank_eq]
          exact minExpansion_mul_finrank_le S X
        exact
          { len := 1, domFlag := domFlag, codFlag := codFlag,
            domFlag_strictMono := by
              rw [Fin.strictMono_iff_lt_succ]; intro i; refine Fin.cases ?_ (fun j ↦ Fin.elim0 j) i
              have : Nontrivial U := Module.nontrivial_of_finrank_pos hU; exact bot_lt_top
            domFlag_zero := rfl, domFlag_last := rfl, codFlag_eq := hcod,
            codFlag_strictMono := by
              rw [Fin.strictMono_iff_lt_succ]; intro i; refine Fin.cases ?_ (fun j ↦ Fin.elim0 j) i
              have : Nontrivial W := Module.nontrivial_of_finrank_pos hWpos; exact bot_lt_top
            codFlag_zero := rfl, codFlag_last := rfl, diagBlock_balanced := hbal,
            slopes_strictMono := fun a b hab ↦ by omega }
      · have hquotStrict : ∀ Xbar : Submodule F (U ⧸ U₁), Xbar ≠ ⊥ →
            minExpansion S * (Module.finrank F Xbar : ℝ) <
              (Module.finrank F (matSpaceImage (quotMatSpace S (le_refl W₁)) Xbar) : ℝ) := by
          intro Xbar hXbar; let Xtilde := Xbar.comap U₁.mkQ
          have hU1_lt : U₁ < Xtilde := lt_of_le_of_ne
            (fun u hu ↦ by simp [Xtilde, (Submodule.Quotient.mk_eq_zero _).mpr hu]) fun heq ↦
            hXbar (by
              have hmap := Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective U₁) Xbar
              have hbot : U₁.map U₁.mkQ = ⊥ := (Submodule.eq_bot_iff _).mpr fun _ ⟨x, hx, hxq⟩ ↦
                hxq ▸ (Submodule.Quotient.mk_eq_zero _).mpr hx
              dsimp [Xtilde] at heq; rw [← hmap, ← heq, hbot])
          have hlt : minExpansion S * (Module.finrank F Xtilde : ℝ) <
              (Module.finrank F (matSpaceImage S Xtilde) : ℝ) :=
            lt_of_le_of_ne (minExpansion_mul_finrank_le S Xtilde) fun h ↦
              hU1_lt.not_ge (hU1max Xtilde h.symm)
          have hdimU : Module.finrank F Xbar + Module.finrank F U₁ = Module.finrank F Xtilde := by
            have hsub := Submodule.finrank_quotient_add_finrank (U₁.comap Xtilde.subtype)
            have hqe := (comapBlockMapEquiv (Abar := ⊥) (Bbar := Xbar) bot_le).trans
              (Submodule.quotEquivOfEqBot _ (by simp [Submodule.ker_subtype]))
            have hbotQ : (⊥ : Submodule F (U ⧸ U₁)).comap U₁.mkQ = U₁ := by simp
            rw [(Submodule.comapSubtypeEquivOfLe hU1_lt.le).finrank_eq] at hsub
            rw [← hbotQ, hqe.finrank_eq, hbotQ] at hsub
            exact hsub
          have hdimW : Module.finrank F (matSpaceImage (quotMatSpace S (le_refl W₁)) Xbar) +
              Module.finrank F W₁ = Module.finrank F (matSpaceImage S Xtilde) := by
            rw [← matSpaceImage_quotMatSpace S (le_refl W₁) Xbar]
            let Y := matSpaceImage S Xtilde
            have hsub := Submodule.finrank_quotient_add_finrank (W₁.comap Y.subtype)
            let q : Y →ₗ[F] W ⧸ W₁ := W₁.mkQ.comp Y.subtype
            have hker : LinearMap.ker q = W₁.comap Y.subtype := by ext y; simp [q]
            have hrange : LinearMap.range q = Y.map W₁.mkQ := by ext w; simp [q]
            have hqe :=
              (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivRange q)
            rw [hrange] at hqe
            have hW1leY : W₁ ≤ Y := matSpaceImage_mono hU1_lt.le
            rwa [(Submodule.comapSubtypeEquivOfLe hW1leY).finrank_eq, hqe.finrank_eq] at hsub
          have hU1_eq : (Module.finrank F W₁ : ℝ) =
              minExpansion S * (Module.finrank F U₁ : ℝ) := hU1min
          have h1 : (Module.finrank F Xtilde : ℝ) =
              (Module.finrank F Xbar : ℝ) + (Module.finrank F U₁ : ℝ) := by
            exact_mod_cast hdimU.symm
          have h2 : (Module.finrank F (matSpaceImage S Xtilde) : ℝ) =
              (Module.finrank F (matSpaceImage (quotMatSpace S (le_refl W₁)) Xbar) : ℝ) +
                (Module.finrank F W₁ : ℝ) := by exact_mod_cast hdimW.symm
          have hmul : minExpansion S * (Module.finrank F Xtilde : ℝ) =
              minExpansion S * (Module.finrank F Xbar : ℝ) +
                minExpansion S * (Module.finrank F U₁ : ℝ) := by rw [h1, mul_add]
          linarith
        have hW1top : W₁ ≠ ⊤ := fun htop ↦ by
          have htop_lt := hquotStrict ⊤ fun hbot ↦ hU1top (by
            have := congrArg (Submodule.comap U₁.mkQ) hbot
            simpa only [Submodule.comap_top, Submodule.comap_bot,
              Submodule.ker_mkQ] using this.symm)
          have hqbot : matSpaceImage (quotMatSpace S (le_refl W₁)) ⊤ = ⊥ := by
            rw [← matSpaceImage_quotMatSpace S (le_refl W₁) ⊤]
            exact (Submodule.eq_bot_iff _).mpr fun _ ⟨w, _, hw⟩ ↦ by
              rw [← hw]; exact (Submodule.Quotient.mk_eq_zero _).mpr (htop ▸ Submodule.mem_top)
          rw [hqbot, finrank_bot, Nat.cast_zero] at htop_lt
          linarith [mul_nonneg (minExpansion_nonneg S)
            (Nat.cast_nonneg (Module.finrank F (⊤ : Submodule F (U ⧸ U₁))))]
        have : Nontrivial (U ⧸ U₁) := Submodule.Quotient.nontrivial_iff.mpr hU1top
        have : Nontrivial (W ⧸ W₁) := Submodule.Quotient.nontrivial_iff.mpr hW1top
        have hUQ_pos : 0 < Module.finrank F (U ⧸ U₁) := Module.finrank_pos_iff.mpr inferInstance
        have hWQ_pos : 0 < Module.finrank F (W ⧸ W₁) := Module.finrank_pos_iff.mpr inferInstance
        have hUQ_lt : Module.finrank F (U ⧸ U₁) < n := by
          have hq := Submodule.finrank_quotient_add_finrank U₁
          have : Nontrivial U₁ := nontrivial_submodule_of_ne_bot hU1ne
          have : 0 < Module.finrank F U₁ := Module.finrank_pos_iff.mpr inferInstance; omega
        have hQFull : HasFullSupport (quotMatSpace S (le_refl W₁)) := by
          rw [hasFullSupport_iff]; refine ⟨fun ubar hubar ↦ by_contra fun hu0 ↦ ?_, ?_⟩
          · have hlt := hquotStrict (Submodule.span F {ubar}) (by simp [hu0])
            have hbot :
                matSpaceImage (quotMatSpace S (le_refl W₁)) (Submodule.span F {ubar}) = ⊥ := by
              rw [matSpaceImage_def, iSup₂_eq_bot]; intro g hg
              exact (Submodule.eq_bot_iff _).mpr fun _ ⟨x, hx, hgx⟩ ↦ by
                obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
                rw [← hgx, map_smul, hubar g hg, smul_zero]
            rw [hbot, finrank_bot, Nat.cast_zero] at hlt
            linarith [mul_nonneg (minExpansion_nonneg S)
              (Nat.cast_nonneg (Module.finrank F (Submodule.span F {ubar})))]
          · rw [← matSpaceImage_quotMatSpace S (le_refl W₁) ⊤, Submodule.comap_top, hStop,
              Submodule.map_top, Submodule.range_mkQ]
        let Fbar := ih _ hUQ_lt (quotMatSpace S (le_refl W₁)) rfl hUQ_pos hWQ_pos hQFull
        have hFbarPos : 0 < Fbar.len := Fbar.len_pos hUQ_pos
        have hSlopeLt : (Module.finrank F W₁ : ℝ) / (Module.finrank F U₁ : ℝ) <
            Fbar.slope ⟨0, hFbarPos⟩ := by
          rw [(slopeFiltration_first_block_spec Fbar hUQ_pos).1]
          have hEq1 : (Module.finrank F W₁ : ℝ) / (Module.finrank F U₁ : ℝ) = minExpansion S :=
            (isMinimizer_iff_ratio S hU1ne).mp hU1min
          rw [hEq1]
          obtain ⟨Xbar, hXbar, hminBar⟩ :=
            exists_minimizer_submodule (quotMatSpace S (le_refl W₁)) hUQ_pos
          have : Nontrivial Xbar := nontrivial_submodule_of_ne_bot hXbar
          rw [← hminBar, lt_div_iff₀ (Nat.cast_pos.mpr (Module.finrank_pos_iff.mpr inferInstance))]
          exact hquotStrict Xbar hXbar
        exact consSlopeFiltration rfl hBal0 Fbar hFbarPos hSlopeLt

/-- The canonical Harder--Narasimhan slope filtration of a full-support matrix space
over finite-dimensional vector spaces (`prop:filtration`). -/
noncomputable def canonicalSlopeFiltration [FiniteDimensional F U] [FiniteDimensional F W]
    (S : Submodule F (U →ₗ[F] W)) (hFull : HasFullSupport S)
    (hU : 0 < Module.finrank F U) (hW : 0 < Module.finrank F W) : SlopeFiltration S :=
  buildSlopeFiltration (Module.finrank F U) S rfl hU hW hFull

private theorem slopeFiltration_ext_aux :
    ∀ (k : ℕ) {U W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
      [FiniteDimensional F U] [FiniteDimensional F W] {S : Submodule F (U →ₗ[F] W)}
      (_hU : 0 < Module.finrank F U) (Fl₁ Fl₂ : SlopeFiltration S),
      Fl₁.len = k → Fl₁ = Fl₂ := by
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
      intro U W _ _ _ _ _ _ S hU Fl₁ Fl₂ hk1
      have hpos1 := Fl₁.len_pos hU; have hpos2 := Fl₂.len_pos hU
      let i1₁ : Fin (Fl₁.len + 1) := ⟨1, Nat.succ_lt_succ hpos1⟩
      let i1₂ : Fin (Fl₂.len + 1) := ⟨1, Nat.succ_lt_succ hpos2⟩
      have hspec1 := slopeFiltration_first_block_spec Fl₁ hU
      have hspec2 := slopeFiltration_first_block_spec Fl₂ hU
      have hU1 : Fl₁.domFlag i1₁ = Fl₂.domFlag i1₂ :=
        le_antisymm (hspec2.2.2 _ hspec1.2.1) (hspec1.2.2 _ hspec2.2.1)
      have hW1 : Fl₁.codFlag i1₁ = Fl₂.codFlag i1₂ := by
        rw [Fl₁.codFlag_eq i1₁, Fl₂.codFlag_eq i1₂, hU1]
      by_cases hlen1 : Fl₁.len = 1
      · have htop2 : Fl₂.domFlag i1₂ = ⊤ := hU1.symm.trans (by
          rw [show i1₁ = Fin.last Fl₁.len from Fin.ext (by simp [i1₁, hlen1]), Fl₁.domFlag_last])
        have hlen2 : Fl₂.len = 1 := by
          by_contra hne
          have hlt := Fl₂.domFlag_strictMono
            (Fin.mk_lt_mk.mpr (Nat.lt_of_le_of_ne hpos2 (Ne.symm hne)) : i1₂ < Fin.last Fl₂.len)
          rw [htop2, show (⟨Fl₂.len, Nat.lt_succ_self Fl₂.len⟩ : Fin (Fl₂.len + 1)) =
            Fin.last Fl₂.len from rfl, Fl₂.domFlag_last] at hlt
          exact lt_irrefl (⊤ : Submodule F U) hlt
        refine SlopeFiltration.ext (hlen1.trans hlen2.symm) fun i ↦ ?_
        cases i using Fin.cases with
        | zero => simp [Fl₁.domFlag_zero, Fl₂.domFlag_zero]
        | succ i =>
            have hi0 : i.val = 0 := by omega
            rw [show i.succ = i1₁ from Fin.ext (by change i.val + 1 = 1; omega), hU1]
            exact congrArg Fl₂.domFlag (Fin.ext (by simp [i1₂, i1₁]))
      · have h1lt1 : 1 < Fl₁.len := Nat.lt_of_le_of_ne hpos1 (Ne.symm hlen1)
        have htop1 : Fl₁.domFlag i1₁ ≠ ⊤ := by
          have h := Fl₁.domFlag_strictMono (Fin.mk_lt_mk.mpr h1lt1 : i1₁ < Fin.last Fl₁.len)
          rw [show (⟨Fl₁.len, Nat.lt_succ_self Fl₁.len⟩ : Fin (Fl₁.len + 1)) =
            Fin.last Fl₁.len from rfl, Fl₁.domFlag_last] at h; exact h.ne
        have h1lt2 : 1 < Fl₂.len := by
          by_contra hle
          have hlen2 : Fl₂.len = 1 := Nat.le_antisymm (Nat.not_lt.mp hle) hpos2
          have htop2 : Fl₂.domFlag i1₂ = ⊤ := by
            rw [show i1₂ = Fin.last Fl₂.len from Fin.ext (by simp [i1₂, hlen2]), Fl₂.domFlag_last]
          exact htop1 (hU1.trans htop2)
        have : Nontrivial (U ⧸ Fl₁.domFlag i1₁) := Submodule.Quotient.nontrivial_iff.mpr htop1
        have hUQ_pos : 0 < Module.finrank F (U ⧸ Fl₁.domFlag i1₁) :=
          Module.finrank_pos_iff.mpr inferInstance
        let T₁ := tailSlopeFiltration Fl₁ h1lt1
        let eU := Submodule.quotEquivOfEq (Fl₂.domFlag i1₂) (Fl₁.domFlag i1₁) hU1.symm
        let eW := Submodule.quotEquivOfEq (Fl₂.codFlag i1₂) (Fl₁.codFlag i1₁) hW1.symm
        have hmapQ : (quotMatSpace S (Fl₂.codFlag_eq i1₂).ge).map
            (eU.arrowCongr eW).toLinearMap = quotMatSpace S (Fl₁.codFlag_eq i1₁).ge := by
          ext f
          simp only [Submodule.mem_map, LinearEquiv.coe_coe, quotMatSpace, LinearMap.mem_range]
          constructor
          · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨s, by ext u; rfl⟩
          · rintro ⟨s, rfl⟩
            exact ⟨quotBlockMap S (Fl₂.codFlag_eq i1₂).ge s, ⟨s, rfl⟩, by ext u; rfl⟩
        let T₂ := ((tailSlopeFiltration Fl₂ h1lt2).mapEquiv eU eW).castSubmodule hmapQ
        have hT := ih (Fl₁.len - 1) (by omega) hUQ_pos T₁ T₂ rfl
        have hlenT : T₁.len = T₂.len := congrArg SlopeFiltration.len hT
        have hlenEq : Fl₁.len = Fl₂.len := by
          have h1 : T₁.len = Fl₁.len - 1 := rfl
          have h2 : T₂.len = Fl₂.len - 1 := (castSubmodule_len hmapQ _).trans rfl
          omega
        refine SlopeFiltration.ext hlenEq fun i ↦ ?_
        by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; simp [Fl₁.domFlag_zero, Fl₂.domFlag_zero]
        · have hi1 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hi0
          let j : Fin (T₁.len + 1) := ⟨i.val - 1, by change i.val - 1 < Fl₁.len - 1 + 1; omega⟩
          have hdomT : T₁.domFlag j = T₂.domFlag (Fin.cast (by rw [hlenT]) j) := by
            have hfn : ∀ {A B : SlopeFiltration (quotMatSpace S (Fl₁.codFlag_eq i1₁).ge)}
                (hAB : A = B) (k : Fin (A.len + 1)),
                A.domFlag k = B.domFlag (Fin.cast (by rw [hAB]) k) := fun hAB k ↦ by subst hAB; rfl
            exact hfn hT j
          have hmap1 : (Fl₁.domFlag i).map (Fl₁.domFlag i1₁).mkQ = T₁.domFlag j := by
            dsimp [T₁, tailSlopeFiltration, j]
            exact congrArg (fun k ↦ (Fl₁.domFlag k).map (Fl₁.domFlag i1₁).mkQ)
              (Fin.ext (by simp; omega))
          have hmap2 :
              (Fl₂.domFlag (Fin.cast (by rw [hlenEq]) i)).map (Fl₁.domFlag i1₁).mkQ =
                T₂.domFlag (Fin.cast (by rw [hlenT]) j) := by
            dsimp [T₂]
            rw [castSubmodule_domFlag hmapQ]
            dsimp [SlopeFiltration.mapEquiv, tailSlopeFiltration]
            have hmap_eq : ∀ Z : Submodule F U,
                (Z.map (Fl₂.domFlag i1₂).mkQ).map eU.toLinearMap = Z.map (Fl₁.domFlag i1₁).mkQ :=
              fun Z ↦ Submodule.ext fun u ↦ by
                have heU : ∀ x : U, eU ((Fl₂.domFlag i1₂).mkQ x) = (Fl₁.domFlag i1₁).mkQ x :=
                  fun _ ↦ rfl
                simp only [Submodule.mem_map, LinearEquiv.coe_coe]
                exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, heU x ▸ h⟩,
                  fun ⟨x, hx, h⟩ ↦ ⟨(Fl₂.domFlag i1₂).mkQ x, ⟨x, hx, rfl⟩, (heU x).symm ▸ h⟩⟩
            rw [hmap_eq]
            exact congrArg (fun k ↦ (Fl₂.domFlag k).map (Fl₁.domFlag i1₁).mkQ)
              (Fin.ext (by change i.val = j.val + 1; simp [j]; omega))
          have heq := congrArg (Submodule.comap (Fl₁.domFlag i1₁).mkQ)
            (hmap1.trans (hdomT.trans hmap2.symm))
          rwa [comap_map_mkQ_eq (Fl₁.domFlag_strictMono.monotone (Fin.mk_le_mk.mpr hi1)),
            comap_map_mkQ_eq (hU1 ▸ Fl₂.domFlag_strictMono.monotone (Fin.mk_le_mk.mpr hi1))] at heq

/-- Uniqueness of the Harder--Narasimhan slope filtration (`prop:filtration`). -/
theorem slopeFiltration_ext [FiniteDimensional F U] [FiniteDimensional F W]
    {S : Submodule F (U →ₗ[F] W)} (hU : 0 < Module.finrank F U)
    (Fl₁ Fl₂ : SlopeFiltration S) : Fl₁ = Fl₂ :=
  slopeFiltration_ext_aux Fl₁.len hU Fl₁ Fl₂ rfl

end FiltrationExistenceAndUniqueness


end Papers.arxiv_2611_11550
