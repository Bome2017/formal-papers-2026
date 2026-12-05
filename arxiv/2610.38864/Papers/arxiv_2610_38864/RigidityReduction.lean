module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kalmanovich, Gabriel Nivasch,
   "All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$", arXiv:2610.38864 (v1),
   https://arxiv.org/abs/2610.38864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AllEven.Defs
public import PaperLib.Geometry.Euclidean.AllEven.Basic
public import PaperLib.Geometry.Euclidean.AllEven.Obstructions
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Rigidity Reduction for All-Even and Line-All-Even Point Sets

Formalization of Sections 1–3 of Kalmanovich and Nivasch,
*"All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$"* (`arXiv:2610.38864v1`,
`AE_paper_v4.tex`, lines 75–305), verified under standard Lean
axioms on canonical `EuclideanGeometry` carriers from `PaperLib.Geometry.Euclidean.AllEven`.
Includes parity wrappers `isAllEven_even_card` and `isLineAllEven_even_card`, planar
characterizations, admissible height-lift equivalence, generic projection, and the rigidity
reduction theorem.
-/

public section

open scoped LinearAlgebra.Projectivization RealInnerProductSpace

namespace Papers.arxiv_2610_38864

open EuclideanGeometry

/-! ### Planar Secant-Direction Sufficiency and Non-Collinearity -/

section PlanarCharacterization

/-- A nonempty finite planar set of even cardinality is all-even if and only if every secant
direction has an even number of occupied parallel lines. -/
theorem isAllEven_finTwo_iff_forall_secantDirections
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (hEven : Even A.card) (hNe : A.Nonempty) :
    IsAllEven A ↔ ∀ ℓ ∈ secantDirections A, Even (lineProjectionCount A ℓ) := by
  rw [isAllEven_finTwo_iff_isLineAllEven, isLineAllEven_iff]
  refine ⟨fun h ℓ _ ↦ h.2 ℓ, fun h ↦ ⟨hNe, fun ℓ ↦ ?_⟩⟩
  by_cases hsec : ℓ ∈ secantDirections A
  · exact h ℓ hsec
  · rwa [lineProjectionCount_eq_card_of_notMem_secantDirections hsec]

/-- A finite planar set is all-even if and only if it has even cardinality, is nonempty, and every
secant direction has an even number of occupied parallel lines. -/
theorem isAllEven_finTwo_iff_even_card_and_secantDirections
    (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsAllEven A ↔
      Even A.card ∧ A.Nonempty ∧
        ∀ ℓ ∈ secantDirections A, Even (lineProjectionCount A ℓ) := by
  refine ⟨fun hA ↦ ?_, fun ⟨hE, hN, hS⟩ ↦
    (isAllEven_finTwo_iff_forall_secantDirections A hE hN).mpr hS⟩
  have hE := IsAllEven.even_card (by omega) hA
  exact ⟨hE, hA.nonempty, (isAllEven_finTwo_iff_forall_secantDirections A hE hA.nonempty).mp hA⟩

/-- Every planar all-even set contains at least four points. -/
theorem four_le_card_of_isAllEven {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : IsAllEven A) : 4 ≤ A.card := by
  have hu : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
    intro h0; have hz := congrArg (· (0 : Fin 2)) h0; simp at hz
  let ℓ := Projectivization.mk ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) hu
  exact (four_le_lineProjectionCount_of_isAllEven hA ℓ).trans (lineProjectionCount_le_card A ℓ)

/-- Every planar all-even set is non-collinear. -/
theorem noncollinear_of_isAllEven {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : IsAllEven A) : ¬ Collinear ℝ (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  have hcard := four_le_card_of_isAllEven hA
  obtain ⟨a₀, ha₀⟩ := hA.nonempty
  rw [collinear_iff_of_mem ha₀] at hcol
  rcases hcol with ⟨v, hv⟩
  by_cases hv0 : v = 0
  · subst hv0
    have hsub : A ⊆ {a₀} := fun p hp ↦ by rcases hv p hp with ⟨r, rfl⟩; simp
    have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton a₀)
    omega
  · let ℓ := Projectivization.mk ℝ v hv0
    have h4 := four_le_lineProjectionCount_of_isAllEven hA ℓ
    have himg : (ℓ.submodule.mkQ '' (A : Set (EuclideanSpace ℝ (Fin 2)))) =
        {ℓ.submodule.mkQ a₀} := by
      ext y
      simp only [Set.mem_image, SetLike.mem_coe, Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ ⟨a₀, ha₀, h.symm⟩⟩
      rintro ⟨p, hp, rfl⟩
      rcases hv p hp with ⟨r, rfl⟩
      rw [vadd_eq_add, map_add, add_eq_right, ← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton v))
    have h1 : lineProjectionCount A ℓ = 1 := by
      rw [lineProjectionCount_def, himg, Set.ncard_singleton]
    omega

end PlanarCharacterization

/-! ### Weak and Strong Conjectures, Parity, and Structural Obstructions -/

section IntroductoryResults

/-- The Seoane-Sepúlveda weak conjecture asserts that every nonempty finite subset of
$\mathbb{R}^3$ has a direction with an odd number of occupied orthogonal planes. -/
theorem seoaneSepulvedaConjecture_iff_odd_plane_direction :
    SeoaneSepulvedaConjecture ↔
      ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        S.Nonempty → ∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 3)), Odd (planeProjectionCount S ℓ) := by
  rw [seoaneSepulvedaConjecture_iff]
  refine ⟨fun hSS S hS ↦ ?_, fun hOdd S hAE ↦ ?_⟩
  · by_contra hnone; push Not at hnone
    exact hSS S (isAllEven_iff.mpr ⟨hS, hnone⟩)
  · obtain ⟨ℓ, hℓ⟩ := hOdd S hAE.nonempty
    exact (Nat.not_odd_iff_even.mpr ((isAllEven_iff.mp hAE).2 ℓ)) hℓ

/-- The Kalmanovich--Nivasch strong conjecture asserts that every finite subset affinely spanning
$\mathbb{R}^3$ has a direction with an odd number of occupied parallel lines. -/
theorem kalmanovichNivaschLineConjecture_iff_odd_line_direction :
    KalmanovichNivaschLineConjecture ↔
      ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ →
          ∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 3)), Odd (lineProjectionCount S ℓ) := by
  rw [kalmanovichNivaschLineConjecture_iff]
  refine ⟨fun hKN S hSpan ↦ ?_, fun hOdd S hSpan hLAE ↦ ?_⟩
  · have hS : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl
      rw [Finset.coe_empty,
        (affineSpan_eq_bot ℝ (P := EuclideanSpace ℝ (Fin 3))).mpr rfl] at hSpan
      exact bot_ne_top hSpan
    by_contra hnone; push Not at hnone
    exact hKN S hSpan (isLineAllEven_iff.mpr ⟨hS, hnone⟩)
  · obtain ⟨ℓ, hℓ⟩ := hOdd S hSpan
    exact (Nat.not_odd_iff_even.mpr ((isLineAllEven_iff.mp hLAE).2 ℓ)) hℓ

/-- Every all-even finite set in $\mathbb{R}^d$ ($d \ge 1$) has even cardinality. -/
theorem isAllEven_even_card {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : IsAllEven S) : Even S.card :=
  IsAllEven.even_card hd hS

/-- Every line-all-even finite set in $\mathbb{R}^d$ ($d \ge 1$) has even cardinality. -/
theorem isLineAllEven_even_card {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : IsLineAllEven S) : Even S.card :=
  IsLineAllEven.even_card hd hS

/-- No nonempty coplanar finite set in $\mathbb{R}^3$ is all-even. -/
theorem not_isAllEven_of_coplanar_3d {S : Finset (EuclideanSpace ℝ (Fin 3))}
    (hS : S.Nonempty)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))) ≤ 2) :
    ¬ IsAllEven S := fun hAE ↦
  let ⟨ℓ, hodd⟩ := exists_odd_planeProjectionCount_of_coplanar hS hdim
  (Nat.not_odd_iff_even.mpr ((isAllEven_iff.mp hAE).2 ℓ)) hodd

/-- Every all-even finite set in $\mathbb{R}^3$ affinely spans $\mathbb{R}^3$. -/
theorem affineSpan_eq_top_of_isAllEven_3d {S : Finset (EuclideanSpace ℝ (Fin 3))}
    (hS : IsAllEven S) : affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ :=
  hS.affineSpan_eq_top

/-- No nonempty centrally symmetric finite set in $\mathbb{R}^3$ is all-even. -/
theorem not_isAllEven_of_centralSymm_3d {S : Finset (EuclideanSpace ℝ (Fin 3))}
    (hS : S.Nonempty) (hc : ∃ c : EuclideanSpace ℝ (Fin 3), ∀ p ∈ S, (2 • c - p) ∈ S) :
    ¬ IsAllEven S :=
  not_isAllEven_of_centralSymm (by omega) hS hc

/-- Dimension monotonicity for the weak problem ($1 \le d \le k$). -/
theorem weakConjecture_dim_monotonicity {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k)
    (h_all : ∀ T : Finset (EuclideanSpace ℝ (Fin d)),
      T.Nonempty → ∃ ℓ, Odd (planeProjectionCount T ℓ))
    {S : Finset (EuclideanSpace ℝ (Fin k))} (hS : S.Nonempty) :
    ∃ ℓ, Odd (planeProjectionCount S ℓ) :=
  exists_odd_planeProjectionCount_higher hd hdk h_all hS

/-- Every planar all-even set embeds into $\mathbb{R}^d$ ($d \ge 2$) as a line-all-even set. -/
theorem allEven_finTwo_embed_isLineAllEven {d : ℕ} (hd : 2 ≤ d)
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : IsAllEven A) :
    IsLineAllEven (A.map ⟨embedFinTwo hd, (embedFinTwo hd).injective⟩) :=
  isLineAllEven_embedFinTwo_of_isAllEven hd hA

/-- Any odd line direction in $\mathbb{R}^3$ yields an odd plane direction. -/
theorem odd_planeProjectionCount_of_odd_lineProjectionCount_3d
    {S : Finset (EuclideanSpace ℝ (Fin 3))}
    (h : ∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 3)), Odd (lineProjectionCount S ℓ)) :
    ∃ ℓ' : ℙ ℝ (EuclideanSpace ℝ (Fin 3)), Odd (planeProjectionCount S ℓ') :=
  exists_odd_planeProjectionCount_of_odd_lineProjectionCount h

/-- Every all-even finite set in $\mathbb{R}^3$ is line-all-even. -/
theorem allEven_implies_lineAllEven_3d {S : Finset (EuclideanSpace ℝ (Fin 3))}
    (hS : IsAllEven S) : IsLineAllEven S :=
  hS.isLineAllEven

/-- The strong line-all-even conjecture implies the weak all-even conjecture in $\mathbb{R}^3$. -/
theorem strongConjecture_implies_weakConjecture :
    KalmanovichNivaschLineConjecture → SeoaneSepulvedaConjecture :=
  kalmanovichNivaschLineConjecture_implies_seoaneSepulvedaConjecture

/-- Dimension monotonicity for the strong problem ($2 \le d \le k$). -/
theorem strongConjecture_dim_monotonicity {d k : ℕ} (hd : 2 ≤ d) (hdk : d ≤ k)
    (h_all : ∀ T : Finset (EuclideanSpace ℝ (Fin d)),
      affineSpan ℝ (T : Set (EuclideanSpace ℝ (Fin d))) = ⊤ →
        ∃ ℓ, Odd (lineProjectionCount T ℓ))
    {S : Finset (EuclideanSpace ℝ (Fin k))}
    (hS : affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin k))) = ⊤) :
    ∃ ℓ, Odd (lineProjectionCount S ℓ) :=
  exists_odd_lineProjectionCount_higher hd hdk h_all hS

end IntroductoryResults

/-! ### Admissible Height Functions and Spatial Affine Span -/

section AdmissibleHeights

/-- A height function $z \colon A \to \mathbb{R}$ is admissible if and only if every pair of
parallel planar secants of $A$ lifts to a pair of parallel secants in $\mathbb{R}^3$. -/
theorem admissibleHeight_iff_liftPoint_areParallelVec
    {A : Finset (EuclideanSpace ℝ (Fin 2))} {z : A → ℝ} :
    IsAdmissibleHeight A z ↔
      ∀ p (hp : p ∈ A) q (hq : q ∈ A) r (hr : r ∈ A) s (hs : s ∈ A),
        p ≠ q → r ≠ s → AreParallelVec (q - p) (s - r) →
          AreParallelVec
            (liftPoint q (z ⟨q, hq⟩) - liftPoint p (z ⟨p, hp⟩))
            (liftPoint s (z ⟨s, hs⟩) - liftPoint r (z ⟨r, hr⟩)) := by
  rw [isAdmissibleHeight_iff_mem]
  refine ⟨fun hz p hp q hq r hr s hs hpq hrs hpar ↦ ?_,
    fun hpar p hp q hq r hr s hs hpq hrs c hc hvec ↦ ?_⟩
  · rcases areParallelVec_iff.mp hpar with ⟨c, hc, hvec⟩
    refine areParallelVec_iff.mpr ⟨c, hc, ?_⟩
    have hz_eq := hz p hp q hq r hr s hs hpq hrs c hc hvec
    ext i; fin_cases i
    · simpa using congrArg (· 0) hvec
    · simpa using congrArg (· 1) hvec
    · simpa using hz_eq
  · rcases areParallelVec_iff.mp
        (hpar p hp q hq r hr s hs hpq hrs (areParallelVec_iff.mpr ⟨c, hc, hvec⟩)) with
      ⟨c', _, hlift_vec⟩
    have hvec' : q - p = c' • (s - r) := by
      ext i; fin_cases i
      · simpa using congrArg (· 0) hlift_vec
      · simpa using congrArg (· 1) hlift_vec
    have hdiff : (c - c') • (s - r) = 0 := by rw [sub_smul, ← hvec, ← hvec', sub_self]
    have hcc' : c = c' := (smul_eq_zero.mp hdiff).elim sub_eq_zero.mp
      (fun hsr ↦ absurd (sub_eq_zero.mp hsr).symm hrs)
    have h2 : z ⟨q, hq⟩ - z ⟨p, hp⟩ = c' * (z ⟨s, hs⟩ - z ⟨r, hr⟩) := by
      simpa using congrArg (· 2) hlift_vec
    rwa [← hcc'] at h2

/-- An admissible height function preserves evenness of projections: $A$ is all-even if and only
if its spatial lift $\widetilde{A}_z$ is line-all-even. -/
theorem admissibleHeight_lift_isLineAllEven_iff
    {A : Finset (EuclideanSpace ℝ (Fin 2))} {z : A → ℝ} (hz : IsAdmissibleHeight A z) :
    IsAllEven A ↔ IsLineAllEven (liftPointSet A z) :=
  isLineAllEven_liftPointSet_iff hz

/-- If $z \colon A \to \mathbb{R}$ is the restriction of an affine function on $\mathbb{R}^2$,
then its spatial lift $\widetilde{A}_z$ fails to affinely span $\mathbb{R}^3$. -/
theorem affineSpan_liftPointSet_ne_top_of_affine
    {A : Finset (EuclideanSpace ℝ (Fin 2))} {z : A → ℝ}
    (haff : ∃ f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, ∀ a : A, z a = f a) :
    affineSpan ℝ (liftPointSet A z : Set (EuclideanSpace ℝ (Fin 3))) ≠ ⊤ := by
  rcases haff with ⟨f, hf⟩
  let proj2 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0, p 1]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> rfl }
  let g_lin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ p 2 - f.linear (proj2 p)
      map_add' := fun p q ↦ by simp only [PiLp.add_apply, map_add]; ring
      map_smul' := fun c p ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul]; ring }
  intro htop
  have hvec_top : vectorSpan ℝ (liftPointSet A z : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ htop
  have hsub_le : vectorSpan ℝ (liftPointSet A z : Set (EuclideanSpace ℝ (Fin 3))) ≤
      LinearMap.ker g_lin := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨p, hp, q, hq, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero]
    rcases mem_liftPointSet_iff.mp hp with ⟨a, ha, rfl⟩
    rcases mem_liftPointSet_iff.mp hq with ⟨b, hb, rfl⟩
    have hpa : proj2 (liftPoint a (z ⟨a, ha⟩)) = a := by ext i; fin_cases i <;> rfl
    have hqb : proj2 (liftPoint b (z ⟨b, hb⟩)) = b := by ext i; fin_cases i <;> rfl
    change z ⟨a, ha⟩ - f.linear (proj2 (liftPoint a (z ⟨a, ha⟩))) =
      z ⟨b, hb⟩ - f.linear (proj2 (liftPoint b (z ⟨b, hb⟩)))
    have hfab : f a - f b = f.linear (a - b) := by
      rw [← vsub_eq_sub, ← vsub_eq_sub, f.linear_apply_vsub]
    rw [hpa, hqb, hf ⟨a, ha⟩, hf ⟨b, hb⟩, ← sub_eq_zero]
    linear_combination hfab + map_sub f.linear a b
  rw [hvec_top, top_le_iff] at hsub_le
  have he2 : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ LinearMap.ker g_lin := by
    rw [hsub_le]; trivial
  have hproj0 : proj2 (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
    ext i; fin_cases i <;> simp [proj2]
  rw [LinearMap.mem_ker] at he2
  change (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 -
      f.linear (proj2 (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) = 0 at he2
  rw [hproj0, map_zero, sub_zero, PiLp.single_eq_same] at he2
  exact one_ne_zero he2

/-- For a non-collinear finite planar set $A \subset \mathbb{R}^2$ and a height function
$z \colon A \to \mathbb{R}$, $\widetilde{A}_z$ affinely spans $\mathbb{R}^3$ if and only if $z$
is not the restriction of an affine function on $\mathbb{R}^2$. -/
theorem affineSpan_liftPointSet_eq_top_iff
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (A : Set (EuclideanSpace ℝ (Fin 2)))) (z : A → ℝ) :
    affineSpan ℝ (liftPointSet A z : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ ↔
      ¬ ∃ f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, ∀ a : A, z a = f a := by
  refine ⟨fun htop haff ↦ affineSpan_liftPointSet_ne_top_of_affine haff htop, fun hnot ↦ ?_⟩
  by_contra hne_top
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; apply hnc
    rw [Finset.coe_empty, collinear_iff_exists_forall_eq_smul_vadd]
    exact ⟨0, 0, fun _ h ↦ absurd h (Set.notMem_empty _)⟩
  obtain ⟨a₀, ha₀⟩ := hAne
  let V := vectorSpan ℝ (liftPointSet A z : Set (EuclideanSpace ℝ (Fin 3)))
  have hLiftNe : (liftPointSet A z : Set (EuclideanSpace ℝ (Fin 3))).Nonempty :=
    Finset.coe_nonempty.mpr (liftPointSet_nonempty.mpr ⟨a₀, ha₀⟩)
  have hV_ne_top : V ≠ ⊤ := fun hVtop ↦ hne_top
    ((AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hLiftNe).mpr hVtop)
  have hV_orth_ne_bot : Vᗮ ≠ ⊥ := fun hbot ↦ by
    have hsum := Submodule.finrank_add_finrank_orthogonal V
    rw [hbot, finrank_bot, add_zero] at hsum
    exact hV_ne_top (Submodule.eq_top_of_finrank_eq hsum)
  obtain ⟨n, hn_mem, hn_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_orth_ne_bot
  have hdot : ∀ (a : EuclideanSpace ℝ (Fin 2)) (ha : a ∈ A),
      n 0 * (a 0 - a₀ 0) + n 1 * (a 1 - a₀ 1) + n 2 * (z ⟨a, ha⟩ - z ⟨a₀, ha₀⟩) = 0 := by
    intro a ha
    have hv : liftPoint a (z ⟨a, ha⟩) - liftPoint a₀ (z ⟨a₀, ha₀⟩) ∈ V := vsub_mem_vectorSpan ℝ
      (mem_liftPointSet_iff.mpr ⟨a, ha, rfl⟩) (mem_liftPointSet_iff.mpr ⟨a₀, ha₀, rfl⟩)
    have hinner := Submodule.inner_right_of_mem_orthogonal hv hn_mem
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at hinner
    simpa [star_trivial, mul_comm] using hinner
  by_cases hn2 : n 2 = 0
  · apply hnc; rw [collinear_iff_of_mem ha₀]
    refine ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![-n 1, n 0], fun a ha ↦ ?_⟩
    have hlin : n 0 * (a 0 - a₀ 0) + n 1 * (a 1 - a₀ 1) = 0 := by
      have hd := hdot a ha; rw [hn2, zero_mul, add_zero] at hd; exact hd
    have hd_ne : n 0 ^ 2 + n 1 ^ 2 ≠ 0 := by
      intro hsq
      have h0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
      have h1 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
      exact hn_ne (by ext i; fin_cases i <;> assumption)
    refine ⟨(n 0 * (a 1 - a₀ 1) - n 1 * (a 0 - a₀ 0)) / (n 0 ^ 2 + n 1 ^ 2), ?_⟩
    ext i; fin_cases i
    · change a 0 = ((n 0 * (a 1 - a₀ 1) - n 1 * (a 0 - a₀ 0)) / (n 0 ^ 2 + n 1 ^ 2)) *
        (-n 1) + a₀ 0
      field_simp; linear_combination n 0 * hlin
    · change a 1 = ((n 0 * (a 1 - a₀ 1) - n 1 * (a 0 - a₀ 0)) / (n 0 ^ 2 + n 1 ^ 2)) *
        n 0 + a₀ 1
      field_simp; linear_combination n 1 * hlin
  · apply hnot
    let α : ℝ := -n 0 / n 2; let β : ℝ := -n 1 / n 2
    let γ : ℝ := z ⟨a₀, ha₀⟩ + (n 0 * a₀ 0 + n 1 * a₀ 1) / n 2
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ α * x 0 + β * x 1
        map_add' := fun x y ↦ by simp only [PiLp.add_apply]; ring
        map_smul' := fun c x ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    refine ⟨L.toAffineMap + AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) γ, fun ⟨a, ha⟩ ↦ ?_⟩
    have hd := hdot a ha; change z ⟨a, ha⟩ = α * a 0 + β * a 1 + γ
    dsimp only [α, β, γ]; field_simp; linarith

end AdmissibleHeights

/-! ### Generic Surjective Projection and the Rigidity Reduction Theorem -/

section RigidityReduction

private noncomputable def momentVec3 (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, t, t ^ 2]

private noncomputable def stepProj32 (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 1 - t * x 0, x 2 - t * x 1]
  map_add' x y := by
    ext i; fin_cases i
    · change (x + y) 1 - t * (x + y) 0 = (x 1 - t * x 0) + (y 1 - t * y 0)
      simp only [PiLp.add_apply]; ring
    · change (x + y) 2 - t * (x + y) 1 = (x 2 - t * x 1) + (y 2 - t * y 1)
      simp only [PiLp.add_apply]; ring
  map_smul' c x := by
    ext i; fin_cases i
    · change (c • x) 1 - t * (c • x) 0 = c * (x 1 - t * x 0)
      simp only [PiLp.smul_apply, smul_eq_mul]; ring
    · change (c • x) 2 - t * (c • x) 1 = c * (x 2 - t * x 1)
      simp only [PiLp.smul_apply, smul_eq_mul]; ring

private theorem surjective_stepProj32 (t : ℝ) : Function.Surjective (stepProj32 t) := fun y ↦
  ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, y 0, y 1 + t * y 0], by
    ext i; fin_cases i
    · change y 0 - t * 0 = y 0; ring
    · change (y 1 + t * y 0) - t * y 0 = y 1; ring⟩

private theorem mem_ker_stepProj32_iff (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ LinearMap.ker (stepProj32 t) ↔ x ∈ ℝ ∙ momentVec3 t := by
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have h0 : x 1 - t * x 0 = 0 := congrArg (· (0 : Fin 2)) hx
    have h1 : x 2 - t * x 1 = 0 := congrArg (· (1 : Fin 2)) hx
    refine ⟨x 0, ?_⟩
    ext i; fin_cases i
    · change x 0 * 1 = x 0; ring
    · change x 0 * t = x 1; linarith
    · change x 0 * t ^ 2 = x 2
      have hx1 : x 1 = t * x 0 := sub_eq_zero.mp h0
      have hx2 : x 2 = t * x 1 := sub_eq_zero.mp h1
      rw [hx2, hx1]; ring
  · subst hc; ext i; fin_cases i
    · change c * t - t * (c * 1) = 0; ring
    · change c * t ^ 2 - t * (c * t) = 0; ring

private theorem exists_momentVec3_notMem_of_finite_submodules
    (F : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin 3)))) (hF : ∀ W ∈ F, W ≠ ⊤) :
    ∃ t : ℝ, ∀ W ∈ F, momentVec3 t ∉ W := by
  classical
  have hfin_W : ∀ W ∈ F, ({t : ℝ | momentVec3 t ∈ W}).Finite := by
    intro W hW
    have hne_bot : Wᗮ ≠ ⊥ := fun hbot ↦ by
      have hsum := Submodule.finrank_add_finrank_orthogonal W
      rw [hbot, finrank_bot, add_zero] at hsum
      exact hF W hW (Submodule.eq_top_of_finrank_eq hsum)
    obtain ⟨n, hn_mem, hn_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let R : Set ℝ := {t : ℝ | momentVec3 t ∈ W}
    have hthree : ∀ t₁ ∈ R, ∀ t₂ ∈ R, ∀ t₃ ∈ R, t₁ = t₂ ∨ t₁ = t₃ ∨ t₂ = t₃ := by
      intro t₁ ht₁ t₂ ht₂ t₃ ht₃
      by_contra hne; push Not at hne
      rcases hne with ⟨h12, h13, h23⟩
      have heq : ∀ t ∈ R, n 0 + n 1 * t + n 2 * t ^ 2 = 0 := fun t ht ↦ by
        have hi := Submodule.inner_right_of_mem_orthogonal ht hn_mem
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at hi
        simpa [momentVec3, star_trivial, mul_comm] using hi
      have h1 := heq t₁ ht₁; have h2 := heq t₂ ht₂; have h3 := heq t₃ ht₃
      have hn2 : n 2 = 0 := (mul_eq_zero.mp (by
        linear_combination (t₂ - t₃) * (h1 - h2) - (t₁ - t₂) * (h2 - h3) :
          (t₁ - t₂) * (t₂ - t₃) * (t₁ - t₃) * n 2 = 0)).resolve_left
        (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h23))
          (sub_ne_zero.mpr h13))
      have hn1 : n 1 = 0 := (mul_eq_zero.mp (by
        linear_combination (h1 - h2) - (t₁ ^ 2 - t₂ ^ 2) * hn2 :
          (t₁ - t₂) * n 1 = 0)).resolve_left (sub_ne_zero.mpr h12)
      have hn0 : n 0 = 0 := by linear_combination h1 - t₁ * hn1 - t₁ ^ 2 * hn2
      exact hn_ne (by ext i; fin_cases i <;> assumption)
    by_cases hR : R.Nonempty
    · obtain ⟨a, ha⟩ := hR
      have hsub : (R \ {a}).Subsingleton := fun b hb c hc ↦ by
        rcases hthree a ha b hb.1 c hc.1 with rfl | rfl | rfl
        · exact absurd rfl hb.2
        · exact absurd rfl hc.2
        · rfl
      exact (hsub.finite.insert a).subset fun x hx ↦
        if hxa : x = a then Or.inl hxa else Or.inr ⟨hx, hxa⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hR; change R.Finite; rw [hR]; exact Set.finite_empty
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff (F.finite_toSet.biUnion hfin_W)).nonempty
  exact ⟨t, fun W hW hmem ↦ ht.2 (Set.mem_biUnion hW hmem)⟩

/-- **Generic projection lemma**: for every finite set $S \subset \mathbb{R}^3$, there exists a
surjective linear map $\pi \colon \mathbb{R}^3 \to \mathbb{R}^2$ that is injective on $S$ and
creates no new parallelisms among secants of $S$. -/
theorem exists_surjective_linearMap_no_new_parallelisms
    (S : Finset (EuclideanSpace ℝ (Fin 3))) :
    ∃ π : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      Function.Surjective π ∧
      Set.InjOn π (S : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, ∀ s ∈ S, p ≠ q → r ≠ s →
        AreParallelVec (π q - π p) (π s - π r) → AreParallelVec (q - p) (s - r) := by
  classical
  let F : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin 3))) :=
    (S.offDiag ×ˢ S.offDiag).attach.image fun pqs ↦
      Submodule.span ℝ
        ({pqs.1.1.2 - pqs.1.1.1, pqs.1.2.2 - pqs.1.2.1} : Set (EuclideanSpace ℝ (Fin 3)))
  have hF : ∀ W ∈ F, W ≠ ⊤ := by
    intro W hW
    simp only [F, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hW
    rcases hW with ⟨⟨pq, rs⟩, _, rfl⟩
    intro htop
    have hle : Module.finrank ℝ (Submodule.span ℝ ({pq.2 - pq.1, rs.2 - rs.1} :
        Set (EuclideanSpace ℝ (Fin 3)))) ≤ 2 :=
      (finrank_span_le_card _).trans (by simpa using Finset.card_le_two)
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hle; omega
  have hmemF : ∀ {p q r s}, p ∈ S → q ∈ S → p ≠ q → r ∈ S → s ∈ S → r ≠ s →
      Submodule.span ℝ ({q - p, s - r} : Set (EuclideanSpace ℝ (Fin 3))) ∈ F := by
    intro p q r s hp hq hpq hr hs hrs
    simp only [F, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_product, Finset.mem_offDiag]
    exact ⟨((p, q), (r, s)), ⟨⟨hp, hq, hpq⟩, ⟨hr, hs, hrs⟩⟩, rfl⟩
  obtain ⟨t, ht⟩ := exists_momentVec3_notMem_of_finite_submodules F hF
  refine ⟨stepProj32 t, surjective_stepProj32 t, ?_, ?_⟩
  · intro p hp q hq hpq
    by_contra hne
    have hker : q - p ∈ LinearMap.ker (stepProj32 t) := by
      rw [LinearMap.mem_ker, map_sub, hpq, sub_self]
    rw [mem_ker_stepProj32_iff, Submodule.mem_span_singleton] at hker
    rcases hker with ⟨c, hc⟩
    have hc0 : c ≠ 0 := fun h ↦
      hne (sub_eq_zero.mp (by rw [h, zero_smul] at hc; exact hc.symm)).symm
    apply ht _ (hmemF hp hq hne hp hq hne)
    rw [show momentVec3 t = c⁻¹ • (q - p) by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · intro p hp q hq r hr s hs hpq hrs hpar
    rcases areParallelVec_iff.mp hpar with ⟨c, hc, hvec⟩
    have hker : (q - p) - c • (s - r) ∈ LinearMap.ker (stepProj32 t) := by
      rw [LinearMap.mem_ker, map_sub, map_smul, map_sub, map_sub, hvec, sub_self]
    rw [mem_ker_stepProj32_iff, Submodule.mem_span_singleton] at hker
    rcases hker with ⟨a, ha⟩
    by_cases ha0 : a = 0
    · rw [ha0, zero_smul, eq_comm, sub_eq_zero] at ha; exact areParallelVec_iff.mpr ⟨c, hc, ha⟩
    · exfalso; apply ht _ (hmemF hp hq hpq hr hs hrs)
      rw [show momentVec3 t = a⁻¹ • ((q - p) - c • (s - r)) by
        rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

/-- **Rigidity reduction theorem**: the strong line-all-even conjecture in $\mathbb{R}^3$ is
equivalent to height-rigidity of every planar all-even set $A \subset \mathbb{R}^2$. -/
theorem kalmanovichNivaschLineConjecture_iff_forall_isAllEven_isHeightRigid :
    KalmanovichNivaschLineConjecture ↔
      ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), IsAllEven A → IsHeightRigid A := by
  classical
  rw [kalmanovichNivaschLineConjecture_iff]
  refine ⟨fun hKN A hA ↦ ?_, fun hHR S hS_span hS_LAE ↦ ?_⟩
  · by_contra hnot_rigid
    rw [isHeightRigid_iff] at hnot_rigid; simp only [not_forall] at hnot_rigid
    rcases hnot_rigid with ⟨z, hz, hnon_aff⟩
    exact hKN (liftPointSet A z)
      ((affineSpan_liftPointSet_eq_top_iff (noncollinear_of_isAllEven hA) z).mpr hnon_aff)
      ((admissibleHeight_lift_isLineAllEven_iff hz).mp hA)
  · obtain ⟨π, hπ_surj, hπ_inj, hπ_par⟩ := exists_surjective_linearMap_no_new_parallelisms S
    have hker_dim : Module.finrank ℝ (LinearMap.ker π) = 1 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker π
      rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin] at hrk
      omega
    have hker_ne_bot : LinearMap.ker π ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hker_dim; omega
    obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
    have hker_eq : LinearMap.ker π = ℝ ∙ k₀ := by
      refine (Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem k₀ (LinearMap.ker π)).mpr hk₀_mem) ?_).symm
      rw [finrank_span_singleton hk₀_ne, hker_dim]
    let ζ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
      { toFun := fun p ↦ ⟪p, k₀⟫ / ⟪k₀, k₀⟫
        map_add' := fun p q ↦ by rw [inner_add_left, add_div]
        map_smul' := fun c p ↦ by
          simp only [real_inner_smul_left, RingHom.id_apply, smul_eq_mul, mul_div_assoc] }
    have hζk : ζ k₀ = 1 := div_self (inner_self_ne_zero.mpr hk₀_ne)
    let Φ₀ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun p ↦ liftPoint (π p) (ζ p)
        map_add' := fun p q ↦ by
          ext i; fin_cases i
          · change (π (p + q)) 0 = (π p) 0 + (π q) 0; simp [map_add]
          · change (π (p + q)) 1 = (π p) 1 + (π q) 1; simp [map_add]
          · change ζ (p + q) = ζ p + ζ q; simp [map_add]
        map_smul' := fun c p ↦ by
          ext i; fin_cases i
          · change (π (c • p)) 0 = c * (π p) 0; simp [map_smul]
          · change (π (c • p)) 1 = c * (π p) 1; simp [map_smul]
          · change ζ (c • p) = c * ζ p; simp [map_smul] }
    have hΦ₀_inj : Function.Injective Φ₀ := by
      rw [injective_iff_map_eq_zero]
      intro p hp
      have h0 : liftPoint (π p) (ζ p) = liftPoint 0 0 := by
        convert hp; ext i; fin_cases i <;> simp
      obtain ⟨hπp, hζp⟩ := liftPoint_injective h0
      have hp_ker : p ∈ LinearMap.ker π := LinearMap.mem_ker.mpr hπp
      rw [hker_eq, Submodule.mem_span_singleton] at hp_ker
      rcases hp_ker with ⟨c, rfl⟩
      rw [map_smul, smul_eq_mul, hζk, mul_one] at hζp; rw [hζp, zero_smul]
    let Φ : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (LinearEquiv.ofInjectiveEndo Φ₀ hΦ₀_inj).toAffineEquiv
    let A : Finset (EuclideanSpace ℝ (Fin 2)) := S.image π
    let z : A → ℝ := fun a ↦ ζ (Classical.choose (Finset.mem_image.mp a.2))
    have hz_eq : ∀ p (hp : p ∈ S), z ⟨π p, Finset.mem_image_of_mem π hp⟩ = ζ p := fun p hp ↦ by
      have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem π hp))
      dsimp only [z]; rw [hπ_inj hspec.1 hp hspec.2]
    have hS'_eq : S.map Φ.toEquiv.toEmbedding = liftPointSet A z := by
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, AffineEquiv.coe_toEquiv,
        mem_liftPointSet_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨π p, Finset.mem_image_of_mem π hp, by rw [hz_eq p hp]; rfl⟩
      · rintro ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        exact ⟨p, hp, by rw [hz_eq p hp]; rfl⟩
    have hz_adm : IsAdmissibleHeight A z := by
      rw [isAdmissibleHeight_iff_mem]
      intro a₁ ha₁ a₂ ha₂ a₃ ha₃ a₄ ha₄ ha12 ha34 c hc hvec
      rcases Finset.mem_image.mp ha₁ with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp ha₂ with ⟨q, hq, rfl⟩
      rcases Finset.mem_image.mp ha₃ with ⟨r, hr, rfl⟩
      rcases Finset.mem_image.mp ha₄ with ⟨s, hs, rfl⟩
      have hpar := hπ_par p hp q hq r hr s hs
        (fun h ↦ ha12 (h ▸ rfl)) (fun h ↦ ha34 (h ▸ rfl)) (areParallelVec_iff.mpr ⟨c, hc, hvec⟩)
      rcases areParallelVec_iff.mp hpar with ⟨c', _, hvec'⟩
      have hcc' : c = c' := by
        have hπ_vec' : π q - π p = c' • (π s - π r) := by
          rw [← map_sub, hvec', map_smul, map_sub]
        have hdiff : (c - c') • (π s - π r) = 0 := by rw [sub_smul, ← hvec, ← hπ_vec', sub_self]
        exact (smul_eq_zero.mp hdiff).elim sub_eq_zero.mp
          (fun hsr ↦ absurd (sub_eq_zero.mp hsr).symm ha34)
      rw [← hcc'] at hvec'
      rw [hz_eq q hq, hz_eq p hp, hz_eq s hs, hz_eq r hr, ← map_sub, hvec', map_smul, smul_eq_mul,
        map_sub]
    have hLift_LAE : IsLineAllEven (liftPointSet A z) := by
      rw [← hS'_eq]; exact (isLineAllEven_map_affineEquiv Φ S).mpr hS_LAE
    obtain ⟨f, hf⟩ := isHeightRigid_iff.mp
      (hHR A ((admissibleHeight_lift_isLineAllEven_iff hz_adm).mpr hLift_LAE)) z hz_adm
    have hne_top := affineSpan_liftPointSet_ne_top_of_affine ⟨f, hf⟩
    have htop_S' : affineSpan ℝ ((S.map Φ.toEquiv.toEmbedding : Finset _) :
        Set (EuclideanSpace ℝ (Fin 3))) = ⊤ := by
      have himg : ((S.map Φ.toEquiv.toEmbedding : Finset _) : Set (EuclideanSpace ℝ (Fin 3))) =
          Φ.toAffineMap '' (S : Set (EuclideanSpace ℝ (Fin 3))) := by ext x; simp
      rw [himg, ← AffineSubspace.map_span, hS_span, eq_top_iff]
      exact fun y _ ↦ ⟨Φ.symm y, trivial, Φ.apply_symm_apply y⟩
    rw [hS'_eq] at htop_S'
    exact hne_top htop_S'

end RigidityReduction

end Papers.arxiv_2610_38864
