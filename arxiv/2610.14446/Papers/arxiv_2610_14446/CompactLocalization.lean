module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Ji, Xiaoquan Xu, "Compact localization
   and co-sobriety of Smyth power spaces", arXiv:2610.14446, https://arxiv.org/abs/2610.14446v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14446.SmythSobrietyAndSubspaces

/-!
# Finite Smyth Iterates, Carriers, and Compact Localization

This module formalizes Section 3 (*Finite Smyth iterates: carriers and compact localization*) of
Wei Ji and Xiaoquan Xu, *"Compact localization and co-sobriety of Smyth power spaces"*
(`arXiv:2610.14446`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_14446.SmythPowerIter`,
  `Papers.arxiv_2610_14446.instTopologicalSpaceSmythPowerIter`,
  `Papers.arxiv_2610_14446.instT0SpaceSmythPowerIterSucc`,
  `Papers.arxiv_2610_14446.t0Space_smythPowerIter_of_pos`,
  `Papers.arxiv_2610_14446.t0Space_smythPowerIter`: finite Smyth iterates $P_S^n(X)$ and
  their $T_0$ separation properties.
- `Papers.arxiv_2610_14446.smythHomeomorph`,
  `Papers.arxiv_2610_14446.smythIterSet`,
  `Papers.arxiv_2610_14446.smythIterSubspaceHomeomorph`,
  `Papers.arxiv_2610_14446.smythIterVal`: saturated subspace identifications
  $P_S^n(Y) \hookrightarrow P_S^n(X)$.
- `Papers.arxiv_2610_14446.smythIterSet_mem_nonemptyCompactSaturateds`,
  `Papers.arxiv_2610_14446.smythIterPrincipalPt`,
  `Papers.arxiv_2610_14446.smythIterSet_succ_eq_nhdsKer` (`lem:iterate-principal`,
  `eq:iterate-principal`): $P_S^n(K) = \uparrow_{P_S^n(X)} P_S^{n-1}(K)$ for $K \in Q(X)$ and
  $n \ge 1$.
- `Papers.arxiv_2610_14446.carrierMapSucc`,
  `Papers.arxiv_2610_14446.carrierMap`,
  `Papers.arxiv_2610_14446.carrierMapSucc_carrier_eq_biUnion` (`eq:carrier-map`,
  `eq:carrier-union`): continuous iterated union carrier maps $c_n : P_S^n(X) \to P_S(X)$.
- `Papers.arxiv_2610_14446.mem_smythIterSet_iff_carrierMap_subset`,
  `Papers.arxiv_2610_14446.carrierMap_least_carrier` (`thm:carrier`, `eq:carrier-criterion`):
  $A \in P_S^n(K) \iff c_n(A) \subseteq K$, making $c_n(A)$ the unique least compact saturated
  carrier of $A$.
- `Papers.arxiv_2610_14446.coSoberSpace_smythPowerIter_iff_forall_compactSaturated`
  (`thm:localization`): for every $n \ge 1$, $P_S^n(X)$ is co-sober if and only if $P_S^n(K)$ is
  co-sober for every $K \in Q(X)$.
-/

public section

namespace Papers.arxiv_2610_14446

open Filter Function Set Topology TopologicalSpace

universe u

/-! ### 1. Finite Smyth Iterates and Basic Homeomorphisms -/

/-- Bundled carrier and topology for the $n$-th finite Smyth power iterate. -/
@[expose] def smythPowerIterPair (X : Type u) (inst : TopologicalSpace X) :
    ℕ → Σ T : Type u, TopologicalSpace T
  | 0 => ⟨X, inst⟩
  | n + 1 =>
    ⟨@SmythPowerSpace (smythPowerIterPair X inst n).1 (smythPowerIterPair X inst n).2,
      @UpperVietorisSpace.instTopologicalSpace
        (smythPowerIterPair X inst n).1 (smythPowerIterPair X inst n).2 _⟩

/-- Canonical `TopologicalSpace` instance on the first projection of `smythPowerIterPair`. -/
instance (priority := 50) instTopologicalSpaceSmythPowerIterPair (X : Type u)
    (inst : TopologicalSpace X) (n : ℕ) :
    TopologicalSpace (smythPowerIterPair X inst n).1 :=
  (smythPowerIterPair X inst n).2

/-- The $n$-th finite Smyth power iterate $P_S^n(X)$, defined recursively by
$P_S^0(X) = X$ and $P_S^{n+1}(X) = P_S(P_S^n(X))$. -/
@[expose] def SmythPowerIter (X : Type u) [inst : TopologicalSpace X] (n : ℕ) : Type u :=
  (smythPowerIterPair X inst n).1

/-- Canonical upper Vietoris topology on the $n$-th Smyth power iterate `SmythPowerIter X n`. -/
instance instTopologicalSpaceSmythPowerIter (X : Type u) [inst : TopologicalSpace X]
    (n : ℕ) : TopologicalSpace (SmythPowerIter X n) :=
  (smythPowerIterPair X inst n).2

/-- Every positive Smyth power iterate `SmythPowerIter X (n + 1)` is a $T_0$ space. -/
instance instT0SpaceSmythPowerIterSucc (X : Type*) [TopologicalSpace X] (n : ℕ) :
    T0Space (SmythPowerIter X (n + 1)) :=
  instT0SpaceSmythPowerSpace (SmythPowerIter X n)

section BasicIterates

variable {X : Type*} [TopologicalSpace X]

/-- Every positive finite Smyth iterate `SmythPowerIter X n` ($n \ge 1$) is a $T_0$ space. -/
theorem t0Space_smythPowerIter_of_pos {n : ℕ} (hn : 1 ≤ n) :
    T0Space (SmythPowerIter X n) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ k => exact instT0SpaceSmythPowerIterSucc X k

/-- Every finite Smyth iterate `SmythPowerIter X n` of a $T_0$ space is a $T_0$ space. -/
theorem t0Space_smythPowerIter [T0Space X] (n : ℕ) :
    T0Space (SmythPowerIter X n) := by
  cases n with
  | zero => exact ‹T0Space X›
  | succ k => exact instT0SpaceSmythPowerIterSucc X k

end BasicIterates

/-- Definitional identification `SmythPowerIter X 0 ≃ₜ X`. -/
def smythPowerIterZeroHomeomorph (X : Type*) [TopologicalSpace X] :
    SmythPowerIter X 0 ≃ₜ X :=
  Homeomorph.refl X

/-- Application formula for `smythPowerIterZeroHomeomorph`. -/
@[simp]
theorem smythPowerIterZeroHomeomorph_apply (X : Type*) [TopologicalSpace X]
    (x : SmythPowerIter X 0) :
    smythPowerIterZeroHomeomorph X x = x := by
  rfl

/-- Inverse application formula for `smythPowerIterZeroHomeomorph`. -/
@[simp]
theorem smythPowerIterZeroHomeomorph_symm_apply (X : Type*) [TopologicalSpace X] (x : X) :
    (smythPowerIterZeroHomeomorph X).symm x = x := by
  rfl

/-- Definitional identification
`SmythPowerIter X (n + 1) ≃ₜ SmythPowerSpace (SmythPowerIter X n)`. -/
def smythPowerIterSuccHomeomorph (X : Type*) [TopologicalSpace X] (n : ℕ) :
    SmythPowerIter X (n + 1) ≃ₜ SmythPowerSpace (SmythPowerIter X n) :=
  Homeomorph.refl (SmythPowerSpace (SmythPowerIter X n))

/-- Application formula for `smythPowerIterSuccHomeomorph`. -/
@[simp]
theorem smythPowerIterSuccHomeomorph_apply (X : Type*) [TopologicalSpace X] (n : ℕ)
    (𝒜 : SmythPowerIter X (n + 1)) :
    smythPowerIterSuccHomeomorph X n 𝒜 = 𝒜 := by
  rfl

/-- Inverse application formula for `smythPowerIterSuccHomeomorph`. -/
@[simp]
theorem smythPowerIterSuccHomeomorph_symm_apply (X : Type*) [TopologicalSpace X] (n : ℕ)
    (𝒜 : SmythPowerSpace (SmythPowerIter X n)) :
    (smythPowerIterSuccHomeomorph X n).symm 𝒜 = 𝒜 := by
  rfl

/-- Definitional identification `SmythPowerIter X 1 ≃ₜ SmythPowerSpace X`. -/
def smythPowerIterOneHomeomorph (X : Type*) [TopologicalSpace X] :
    SmythPowerIter X 1 ≃ₜ SmythPowerSpace X :=
  Homeomorph.refl (SmythPowerSpace X)

/-- Application formula for `smythPowerIterOneHomeomorph`. -/
@[simp]
theorem smythPowerIterOneHomeomorph_apply (X : Type*) [TopologicalSpace X]
    (K : SmythPowerIter X 1) :
    smythPowerIterOneHomeomorph X K = K := by
  rfl

/-- Inverse application formula for `smythPowerIterOneHomeomorph`. -/
@[simp]
theorem smythPowerIterOneHomeomorph_symm_apply (X : Type*) [TopologicalSpace X]
    (K : SmythPowerSpace X) :
    (smythPowerIterOneHomeomorph X).symm K = K := by
  rfl

/-! ### 2. Functoriality on Homeomorphisms and Saturated Subspace Identifications -/

/-- A homeomorphism `e : A ≃ₜ B` induces a canonical homeomorphism
`SmythPowerSpace A ≃ₜ SmythPowerSpace B`. -/
def smythHomeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    SmythPowerSpace A ≃ₜ SmythPowerSpace B where
  toFun K := ⟨e '' K.carrier, K.mem_family.1.image e,
    e.isCompactSaturated_image.mpr K.mem_family.2⟩
  invFun L := ⟨e ⁻¹' L.carrier, by
      obtain ⟨y, hy⟩ := L.mem_family.1
      exact ⟨e.symm y, by simpa using hy⟩,
    e.isCompactSaturated_preimage.mpr L.mem_family.2⟩
  left_inv K := by
    ext x
    simp
  right_inv L := by
    ext y
    simp
  continuous_toFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨U, hUo, rfl⟩
    have hpre : (fun K : SmythPowerSpace A ↦
        (⟨e '' K.carrier, K.mem_family.1.image e,
          e.isCompactSaturated_image.mpr K.mem_family.2⟩ : SmythPowerSpace B)) ⁻¹'
          UpperVietorisSpace.upperBox U =
        UpperVietorisSpace.upperBox (e ⁻¹' U) := by
      ext K
      simp [UpperVietorisSpace.mem_upperBox_iff, image_subset_iff]
    rw [hpre]
    exact UpperVietorisSpace.isOpen_upperBox (hUo.preimage e.continuous)
  continuous_invFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨V, hVo, rfl⟩
    have hpre : (fun L : SmythPowerSpace B ↦
        (⟨e ⁻¹' L.carrier, by
          obtain ⟨y, hy⟩ := L.mem_family.1
          exact ⟨e.symm y, by simpa using hy⟩,
          e.isCompactSaturated_preimage.mpr L.mem_family.2⟩ : SmythPowerSpace A)) ⁻¹'
          UpperVietorisSpace.upperBox V =
        UpperVietorisSpace.upperBox (e.symm ⁻¹' V) := by
      ext L
      change (e ⁻¹' L.carrier) ⊆ V ↔ L.carrier ⊆ e.symm ⁻¹' V
      constructor
      · intro h y hy
        have hmem : e.symm y ∈ e ⁻¹' L.carrier := by simpa using hy
        exact h hmem
      · intro h x hx
        simpa using h hx
    rw [hpre]
    exact UpperVietorisSpace.isOpen_upperBox (hVo.preimage e.symm.continuous)

/-- Carrier formula for `smythHomeomorph`. -/
@[simp]
theorem smythHomeomorph_apply_carrier {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (K : SmythPowerSpace A) :
    (smythHomeomorph e K).carrier = e '' K.carrier := by
  rfl

/-- Carrier formula for `(smythHomeomorph e).symm`. -/
@[simp]
theorem smythHomeomorph_symm_apply_carrier {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (L : SmythPowerSpace B) :
    ((smythHomeomorph e).symm L).carrier = e ⁻¹' L.carrier := by
  rfl

section SaturatedSubspaces

variable {X : Type*} [TopologicalSpace X]

/-- Iterated subspace trace of `Y : Set X` inside `SmythPowerIter X n`, corresponding to
$P_S^n(Y) \subseteq P_S^n(X)$ when $Y$ is saturated in $X$. -/
def smythIterSet (Y : Set X) : (n : ℕ) → Set (SmythPowerIter X n)
  | 0 => Y
  | n + 1 => {𝒜 : SmythPowerSpace (SmythPowerIter X n) | 𝒜.carrier ⊆ smythIterSet Y n}

/-- Definitional formula for `smythIterSet` at level `0`. -/
theorem smythIterSet_zero (Y : Set X) :
    smythIterSet Y 0 = Y := by
  rfl

/-- Definitional formula for `smythIterSet` at successor level `n + 1`. -/
theorem smythIterSet_succ (Y : Set X) (n : ℕ) :
    smythIterSet Y (n + 1) =
      {𝒜 : SmythPowerIter X (n + 1) | 𝒜.carrier ⊆ smythIterSet Y n} := by
  rfl

/-- Membership characterization for `smythIterSet` at successor level `n + 1`. -/
@[simp]
theorem mem_smythIterSet_succ_iff (Y : Set X) (n : ℕ) (𝒜 : SmythPowerIter X (n + 1)) :
    𝒜 ∈ smythIterSet Y (n + 1) ↔ 𝒜.carrier ⊆ smythIterSet Y n := by
  rfl

/-- If `Y : Set X` is saturated (`StableUnderGeneralization`), then `smythIterSet Y n` is
saturated in `SmythPowerIter X n` for every `n : ℕ`. -/
theorem stableUnderGeneralization_smythIterSet {Y : Set X}
    (hY : StableUnderGeneralization Y) (n : ℕ) :
    StableUnderGeneralization (smythIterSet Y n) := by
  cases n with
  | zero => exact hY
  | succ k =>
    intro 𝒜₁ 𝒜₂ hsp h𝒜₂
    rw [mem_smythIterSet_succ_iff] at h𝒜₂ ⊢
    exact (smyth_specializes_iff.mp hsp).trans h𝒜₂

/-- Repeated application of `saturatedSubspaceSmythHomeomorph` identifies `SmythPowerIter Y n`
homeomorphically with the subspace `smythIterSet Y n` of `SmythPowerIter X n`. -/
def smythIterSubspaceHomeomorph {Y : Set X} (hY : StableUnderGeneralization Y) :
    (n : ℕ) → SmythPowerIter Y n ≃ₜ smythIterSet Y n
  | 0 => Homeomorph.refl Y
  | n + 1 =>
    (smythHomeomorph (smythIterSubspaceHomeomorph hY n)).trans
      (saturatedSubspaceSmythHomeomorph (stableUnderGeneralization_smythIterSet hY n))

/-- Value formula for `smythIterSubspaceHomeomorph` at level `0`. -/
@[simp]
theorem smythIterSubspaceHomeomorph_zero_apply {Y : Set X}
    (hY : StableUnderGeneralization Y) (y : Y) :
    (smythIterSubspaceHomeomorph hY 0 y).1 = (y : X) := by
  rfl

/-- The canonical topological embedding `SmythPowerIter Y n → SmythPowerIter X n` for a
saturated subspace `Y : Set X`. -/
def smythIterVal {Y : Set X} (hY : StableUnderGeneralization Y) (n : ℕ) :
    SmythPowerIter Y n → SmythPowerIter X n :=
  fun A ↦ (smythIterSubspaceHomeomorph hY n A).1

/-- Definitional formula for `smythIterVal`. -/
theorem smythIterVal_def {Y : Set X} (hY : StableUnderGeneralization Y) (n : ℕ)
    (A : SmythPowerIter Y n) :
    smythIterVal hY n A = (smythIterSubspaceHomeomorph hY n A).1 := by
  rfl

/-- At level `0`, `smythIterVal` is the subtype inclusion `Y → X`. -/
@[simp]
theorem smythIterVal_zero {Y : Set X} (hY : StableUnderGeneralization Y)
    (y : Y) :
    smythIterVal hY 0 y = (y : X) := by
  rfl

/-- Carrier formula for `smythIterVal` at successor level `n + 1`. -/
@[simp]
theorem smythIterVal_succ_carrier {Y : Set X} (hY : StableUnderGeneralization Y) (n : ℕ)
    (𝒜 : SmythPowerIter Y (n + 1)) :
    (smythIterVal hY (n + 1) 𝒜).carrier = smythIterVal hY n '' 𝒜.carrier := by
  let 𝒜' : SmythPowerSpace (SmythPowerIter Y n) := 𝒜
  change ((saturatedSubspaceSmythHomeomorph (stableUnderGeneralization_smythIterSet hY n)
      (smythHomeomorph (smythIterSubspaceHomeomorph hY n) 𝒜')).1).carrier =
    (Subtype.val ∘ smythIterSubspaceHomeomorph hY n) '' 𝒜'.carrier
  rw [saturatedSubspaceSmythHomeomorph_apply_carrier, smythHomeomorph_apply_carrier,
    Set.image_comp]

/-- Every `smythIterVal hY n A` lies in `smythIterSet Y n`. -/
@[simp]
theorem smythIterVal_mem_smythIterSet {Y : Set X} (hY : StableUnderGeneralization Y)
    (n : ℕ) (A : SmythPowerIter Y n) :
    smythIterVal hY n A ∈ smythIterSet Y n :=
  (smythIterSubspaceHomeomorph hY n A).2

/-- `smythIterVal hY n : SmythPowerIter Y n → SmythPowerIter X n` is a topological embedding. -/
theorem isEmbedding_smythIterVal {Y : Set X} (hY : StableUnderGeneralization Y) (n : ℕ) :
    IsEmbedding (smythIterVal hY n) :=
  IsEmbedding.subtypeVal.comp (smythIterSubspaceHomeomorph hY n).isEmbedding

/-- The range of `smythIterVal hY n` equals `smythIterSet Y n`. -/
theorem range_smythIterVal {Y : Set X} (hY : StableUnderGeneralization Y) (n : ℕ) :
    Set.range (smythIterVal hY n) = smythIterSet Y n := by
  ext A
  refine ⟨?_, fun hA ↦ ?_⟩
  · rintro ⟨B, rfl⟩
    exact smythIterVal_mem_smythIterSet hY n B
  · refine ⟨(smythIterSubspaceHomeomorph hY n).symm ⟨A, hA⟩, ?_⟩
    rw [smythIterVal_def, Homeomorph.apply_symm_apply]

/-! ### 3. Principal Saturations of Iterates (`lem:iterate-principal`, `eq:iterate-principal`) -/

/-- Lemma 3.1 (`lem:iterate-principal`, part 1): for `K : SmythPowerSpace X` and every `n : ℕ`,
`smythIterSet K.carrier n` (representing $P_S^n(K)$) is nonempty, compact, and saturated in
`SmythPowerIter X n`. -/
theorem smythIterSet_mem_nonemptyCompactSaturateds (K : SmythPowerSpace X) (n : ℕ) :
    smythIterSet K.carrier n ∈ nonemptyCompactSaturateds (SmythPowerIter X n) := by
  induction n with
  | zero =>
    rw [smythIterSet_zero]
    exact K.mem_family
  | succ k ih =>
    let p : SmythPowerIter X (k + 1) := ⟨smythIterSet K.carrier k, ih⟩
    have heq : smythIterSet K.carrier (k + 1) =
        nhdsKer ({p} : Set (SmythPowerIter X (k + 1))) :=
      (smyth_nhdsKer_singleton_eq p).symm
    rw [heq]
    exact nhdsKer_singleton_mem_nonemptyCompactSaturateds p

/-- The point in `SmythPowerIter X (n + 1)` representing $P_S^n(K)$ for `K : SmythPowerSpace X`.
-/
def smythIterPrincipalPt (K : SmythPowerSpace X) (n : ℕ) : SmythPowerIter X (n + 1) :=
  ⟨smythIterSet K.carrier n, smythIterSet_mem_nonemptyCompactSaturateds K n⟩

/-- Definitional formula for `smythIterPrincipalPt`. -/
theorem smythIterPrincipalPt_def (K : SmythPowerSpace X) (n : ℕ) :
    smythIterPrincipalPt K n =
      ⟨smythIterSet K.carrier n, smythIterSet_mem_nonemptyCompactSaturateds K n⟩ := by
  rfl

/-- Carrier formula for `smythIterPrincipalPt`. -/
@[simp]
theorem smythIterPrincipalPt_carrier (K : SmythPowerSpace X) (n : ℕ) :
    (smythIterPrincipalPt K n).carrier = smythIterSet K.carrier n := by
  rfl

/-- Equation (3) (`eq:iterate-principal`) of Lemma 3.1 (`lem:iterate-principal`): for
`K : SmythPowerSpace X` and `n : ℕ`, `smythIterSet K.carrier (n + 1)` equals the principal
saturation `nhdsKer {smythIterPrincipalPt K n}` in `SmythPowerIter X (n + 1)`. -/
theorem smythIterSet_succ_eq_nhdsKer (K : SmythPowerSpace X) (n : ℕ) :
    smythIterSet K.carrier (n + 1) =
      nhdsKer ({smythIterPrincipalPt K n} : Set (SmythPowerIter X (n + 1))) :=
  (smyth_nhdsKer_singleton_eq (smythIterPrincipalPt K n)).symm

/-- For every `K : SmythPowerSpace X` and `n : ℕ`, `smythIterSet K.carrier n` is compact
saturated in `SmythPowerIter X n`. -/
theorem isCompactSaturated_smythIterSet (K : SmythPowerSpace X) (n : ℕ) :
    IsCompactSaturated (smythIterSet K.carrier n) :=
  (smythIterSet_mem_nonemptyCompactSaturateds K n).2

end SaturatedSubspaces

/-! ### 4. Iterated Carrier Maps (`eq:carrier-map`, `eq:carrier-union`) -/

/-- Recursive carrier map $c_{k+1} : P_S^{k+1}(X) \to P_S(X)$ (`eq:carrier-map`), defined by
$c_1 = \mathrm{id}_{P_S(X)}$ and $c_{k+2} = c_{k+1} \circ \mu_{P_S^k(X)}$. -/
def carrierMapSucc (X : Type*) [TopologicalSpace X] :
    (k : ℕ) → SmythPowerIter X (k + 1) → SmythPowerSpace X
  | 0 => id
  | k + 1 => carrierMapSucc X k ∘ smythUnion (SmythPowerIter X k)

/-- Carrier map $c_n : P_S^n(X) \to P_S(X)$ for $n \ge 1$ (`eq:carrier-map`). -/
def carrierMap (X : Type*) [TopologicalSpace X] :
    (n : ℕ) → 1 ≤ n → SmythPowerIter X n → SmythPowerSpace X
  | 0, hn => absurd hn (by decide)
  | k + 1, _ => carrierMapSucc X k

section CarrierMapProps

variable {X : Type*} [TopologicalSpace X]

/-- Base formula $c_1(A) = A$ for `carrierMapSucc X 0`. -/
@[simp]
theorem carrierMapSucc_zero (A : SmythPowerIter X 1) :
    carrierMapSucc X 0 A = A := by
  rfl

/-- Recursive formula for `carrierMapSucc X (k + 1)`. -/
theorem carrierMapSucc_succ (k : ℕ) (𝒜 : SmythPowerIter X (k + 2)) :
    carrierMapSucc X (k + 1) 𝒜 =
      carrierMapSucc X k (smythUnion (SmythPowerIter X k) 𝒜) := by
  rfl

/-- Composition formula for `carrierMapSucc X (k + 1)` (`eq:carrier-map`). -/
theorem carrierMapSucc_succ_eq (k : ℕ) :
    carrierMapSucc X (k + 1) =
      carrierMapSucc X k ∘ smythUnion (SmythPowerIter X k) := by
  rfl

/-- Identification of `carrierMap` at successor level `k + 1` with `carrierMapSucc X k`. -/
theorem carrierMap_succ (k : ℕ) (hk : 1 ≤ k + 1) :
    carrierMap X (k + 1) hk = carrierMapSucc X k := by
  rfl

/-- Base formula $c_1(A) = A$ for `carrierMap X 1`. -/
@[simp]
theorem carrierMap_one (h1 : 1 ≤ 1) (A : SmythPowerIter X 1) :
    carrierMap X 1 h1 A = A := by
  rfl

/-- Equation (5) (`eq:carrier-union`): the underlying set of `carrierMapSucc X (k + 1) 𝒜` is the
union of the underlying sets `(carrierMapSucc X k A).carrier` over `A ∈ 𝒜.carrier`. -/
theorem carrierMapSucc_carrier_eq_biUnion (k : ℕ) (𝒜 : SmythPowerIter X (k + 2)) :
    (carrierMapSucc X (k + 1) 𝒜).carrier =
      ⋃ A ∈ 𝒜.carrier, (carrierMapSucc X k A).carrier := by
  induction k with
  | zero =>
    let 𝒜' : SmythPowerSpace (SmythPowerSpace X) := 𝒜
    change (smythUnion X 𝒜').carrier = ⋃ A ∈ 𝒜'.carrier, A.carrier
    exact smythUnion_carrier 𝒜'
  | succ k ih =>
    let 𝒜' : SmythPowerSpace (SmythPowerSpace (SmythPowerIter X (k + 1))) := 𝒜
    change (carrierMapSucc X (k + 1) (smythUnion (SmythPowerIter X (k + 1)) 𝒜')).carrier =
      ⋃ A ∈ 𝒜'.carrier, (carrierMapSucc X (k + 1) A).carrier
    have h1 : (carrierMapSucc X (k + 1)
          (smythUnion (SmythPowerIter X (k + 1)) 𝒜')).carrier =
        ⋃ B ∈ (smythUnion (SmythPowerIter X (k + 1)) 𝒜').carrier,
          (carrierMapSucc X k B).carrier :=
      ih (smythUnion (SmythPowerIter X (k + 1)) 𝒜')
    rw [h1]
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨B, hB, hxB⟩
      change B ∈ (smythUnion (SmythPowerIter X (k + 1)) 𝒜').carrier at hB
      rw [mem_smythUnion_iff] at hB
      obtain ⟨A, hA𝒜, hBA⟩ := hB
      refine ⟨A, hA𝒜, ?_⟩
      rw [ih A]
      exact mem_biUnion hBA hxB
    · rintro ⟨A, hA𝒜, hxA⟩
      rw [ih A] at hxA
      obtain ⟨B, hBA, hxB⟩ := mem_iUnion₂.mp hxA
      refine ⟨B, ?_, hxB⟩
      let B' : SmythPowerIter X (k + 1) := B
      change B' ∈ (smythUnion (SmythPowerIter X (k + 1)) 𝒜').carrier
      rw [mem_smythUnion_iff]
      exact ⟨A, hA𝒜, hBA⟩

/-- Continuity of `carrierMapSucc X k` for every `k : ℕ`. -/
theorem continuous_carrierMapSucc (k : ℕ) :
    Continuous (carrierMapSucc X k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih => exact ih.comp continuous_smythUnion

/-- Continuity of `carrierMap X n hn` for every `n ≥ 1`. -/
theorem continuous_carrierMap (n : ℕ) (hn : 1 ≤ n) :
    Continuous (carrierMap X n hn) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ k => exact continuous_carrierMapSucc k

/-! ### 5. Carrier Criterion and Compact Localization (`thm:carrier`, `thm:localization`) -/

/-- Carrier criterion (`thm:carrier`, `eq:carrier-criterion`), successor-indexed form:
$A \in P_S^{k+1}(K) \iff c_{k+1}(A) \subseteq K$. -/
theorem mem_smythIterSet_iff_carrierMapSucc_subset (k : ℕ) (A : SmythPowerIter X (k + 1))
    (K : SmythPowerSpace X) :
    A ∈ smythIterSet K.carrier (k + 1) ↔ (carrierMapSucc X k A).carrier ⊆ K.carrier := by
  induction k with
  | zero =>
    rw [mem_smythIterSet_succ_iff, smythIterSet_zero, carrierMapSucc_zero]
    rfl
  | succ k ih =>
    rw [mem_smythIterSet_succ_iff, carrierMapSucc_carrier_eq_biUnion, iUnion₂_subset_iff]
    exact forall₂_congr fun B _ ↦ ih B

/-- Theorem 3.2 (`thm:carrier`, `eq:carrier-criterion`): for $n \ge 1$, $A \in P_S^n(X)$, and
$K \in Q(X)$, one has $A \in P_S^n(K) \iff c_n(A) \subseteq K$. -/
theorem mem_smythIterSet_iff_carrierMap_subset {n : ℕ} (hn : 1 ≤ n)
    (A : SmythPowerIter X n) (K : SmythPowerSpace X) :
    A ∈ smythIterSet K.carrier n ↔ (carrierMap X n hn A).carrier ⊆ K.carrier := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ k => exact mem_smythIterSet_iff_carrierMapSucc_subset k A K

/-- Every `A : SmythPowerIter X (k + 1)` is carried by `carrierMapSucc X k A`. -/
theorem mem_smythIterSet_self_carrierMapSucc (k : ℕ) (A : SmythPowerIter X (k + 1)) :
    A ∈ smythIterSet (carrierMapSucc X k A).carrier (k + 1) :=
  (mem_smythIterSet_iff_carrierMapSucc_subset k A (carrierMapSucc X k A)).mpr Subset.rfl

/-- Every `A : SmythPowerIter X n` ($n \ge 1$) is carried by `carrierMap X n hn A`. -/
theorem mem_smythIterSet_self_carrierMap {n : ℕ} (hn : 1 ≤ n) (A : SmythPowerIter X n) :
    A ∈ smythIterSet (carrierMap X n hn A).carrier n :=
  (mem_smythIterSet_iff_carrierMap_subset hn A (carrierMap X n hn A)).mpr Subset.rfl

/-- Theorem 3.2 (`thm:carrier`, least carrier property): `carrierMap X n hn A` is the unique
least member of `SmythPowerSpace X` (under inclusion) carrying `A`. -/
theorem carrierMap_least_carrier {n : ℕ} (hn : 1 ≤ n) (A : SmythPowerIter X n) :
    (A ∈ smythIterSet (carrierMap X n hn A).carrier n ∧
      ∀ K : SmythPowerSpace X,
        A ∈ smythIterSet K.carrier n → (carrierMap X n hn A).carrier ⊆ K.carrier) ∧
    ∀ C : SmythPowerSpace X,
      (A ∈ smythIterSet C.carrier n ∧
        ∀ K : SmythPowerSpace X, A ∈ smythIterSet K.carrier n → C.carrier ⊆ K.carrier) →
      C = carrierMap X n hn A := by
  refine ⟨⟨mem_smythIterSet_self_carrierMap hn A, fun K hK ↦
    (mem_smythIterSet_iff_carrierMap_subset hn A K).mp hK⟩, ?_⟩
  rintro C ⟨hAC, hCmin⟩
  exact UpperVietorisSpace.ext
    (Subset.antisymm (hCmin _ (mem_smythIterSet_self_carrierMap hn A))
      ((mem_smythIterSet_iff_carrierMap_subset hn A C).mp hAC))

/-- Theorem 3.3 (`thm:localization`, Finite compact localization): for every `n ≥ 1`,
`SmythPowerIter X n` is co-sober if and only if `SmythPowerIter K.carrier n` is co-sober for
every `K : SmythPowerSpace X`. -/
theorem coSoberSpace_smythPowerIter_iff_forall_compactSaturated {n : ℕ} (hn : 1 ≤ n) :
    CoSoberSpace (SmythPowerIter X n) ↔
      ∀ K : SmythPowerSpace X, CoSoberSpace (SmythPowerIter K.carrier n) := by
  constructor
  · intro _ K
    have hsat : StableUnderGeneralization (smythIterSet K.carrier n) :=
      stableUnderGeneralization_smythIterSet K.mem_family.2.stableUnderGeneralization n
    have hsub : CoSoberSpace (smythIterSet K.carrier n) :=
      coSoberSpace_of_stableUnderGeneralization hsat
    exact (smythIterSubspaceHomeomorph
      K.mem_family.2.stableUnderGeneralization n).symm.coSoberSpace
  · intro hK_cosob
    have ht0 : T0Space (SmythPowerIter X n) := t0Space_smythPowerIter_of_pos hn
    refine ⟨fun {G} hG ↦ ?_⟩
    let Gpt : SmythPowerIter X (n + 1) := ⟨G, hG.mem_nonemptyCompactSaturateds⟩
    let K : SmythPowerSpace X := carrierMap X (n + 1) (Nat.le_succ_of_le hn) Gpt
    have hG_mem : Gpt ∈ smythIterSet K.carrier (n + 1) :=
      mem_smythIterSet_self_carrierMap (Nat.le_succ_of_le hn) Gpt
    have hG_sub : G ⊆ smythIterSet K.carrier n :=
      (mem_smythIterSet_succ_iff K.carrier n Gpt).mp hG_mem
    have hsat : StableUnderGeneralization (smythIterSet K.carrier n) :=
      stableUnderGeneralization_smythIterSet K.mem_family.2.stableUnderGeneralization n
    have hG_sub_kirr : IsKIrreducible ((↑) ⁻¹' G : Set (smythIterSet K.carrier n)) :=
      isKIrreducible_preimage_of_stableUnderGeneralization hsat hG hG_sub
    have hsub_cosob : CoSoberSpace (smythIterSet K.carrier n) := by
      have := hK_cosob K
      exact (smythIterSubspaceHomeomorph K.mem_family.2.stableUnderGeneralization n).coSoberSpace
    obtain ⟨A₀, hA₀⟩ := @CoSoberSpace.exists_eq_nhdsKer_singleton _ _ hsub_cosob _ hG_sub_kirr
    refine ⟨A₀.1, Subset.antisymm (fun B hBG ↦ ?_) (fun B hBker ↦ ?_)⟩
    · have hB_sub : (⟨B, hG_sub hBG⟩ : smythIterSet K.carrier n) ∈
          nhdsKer ({A₀} : Set (smythIterSet K.carrier n)) :=
        hA₀ ▸ hBG
      exact mem_nhdsKer_singleton.mpr
        ((mem_nhdsKer_singleton.mp hB_sub).map continuous_subtype_val)
    · have hBA : B ⤳ A₀.1 := mem_nhdsKer_singleton.mp hBker
      have hB_mem : B ∈ smythIterSet K.carrier n := hsat hBA A₀.2
      have hB₀_sp : (⟨B, hB_mem⟩ : smythIterSet K.carrier n) ⤳ A₀ :=
        IsInducing.subtypeVal.specializes_iff.mp hBA
      have hB₀_pre : (⟨B, hB_mem⟩ : smythIterSet K.carrier n) ∈
          ((↑) ⁻¹' G : Set (smythIterSet K.carrier n)) :=
        hA₀.symm ▸ mem_nhdsKer_singleton.mpr hB₀_sp
      exact hB₀_pre

end CarrierMapProps

end Papers.arxiv_2610_14446
