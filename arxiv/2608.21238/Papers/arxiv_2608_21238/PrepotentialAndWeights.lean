module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas P. Braun, Oscar Lewis, Matteo
   Sacchi, Sakura Schafer-Nameki, "$G_2$-Manifolds from 4d $\mathcal{N}=1$ Quivers",
   arXiv:2608.21238 (v1), https://arxiv.org/abs/2608.21238v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_21238.Lattice

/-!
# The $\mathfrak{so}(16)$ Weight Map, $E_8$ Fluxes, and Prepotentials

Formalizes Sections 2.1–2.2 and Sections 3.2–3.3 of Braun, Lewis, Sacchi, and Schäfer-Nameki,
*$G_2$-Manifolds from 4d $\mathcal{N}=1$ Quivers* (`arXiv:2608.21238v1`):

- The $\mathfrak{so}(16)$ ($\mathrm{Spin}(16)$) weight lattice `so16WeightLattice`, the
  field-theory $E_8$ coweight/flux lattice `fieldTheoryE8Lattice`
  (Equation `\label{eq: field theory fluxes}`), and the basic flux tube weight
  $\mathcal{F}_{\mathrm{basic}} = (-\frac{1}{2}, \dots, -\frac{1}{2})$
  (Equation `\label{eq:basicflux}`).
- The representation-theoretic weight homomorphism $N : I_{1,9} \to \mathbb{Q}^8$ (`weightMap`),
  its surjectivity onto `so16WeightLattice`, its kernel $\langle F, E \rangle_{\mathbb{Z}}$, its
  exact bilinear identity on $I_{1,9}$ and anti-isometry $N(x)\cdot N(y) = -(x\cdot y)$ on
  $E^\perp$ (repaired Equation (3.23) + genuine-carrier counterexample outside $E^\perp$), and its
  bijection from $\Lambda_{E_8}$ onto `fieldTheoryE8Lattice`.
- The Kähler class $J$, curve volume formulas (`curveVolume`), and agreement between the geometric
  prepotential $-\frac{1}{6}\int J^3$ and the Intriligator–Morrison–Seiberg prepotential
  $\mathcal{F}_{\mathrm{IMS}}$ in both the resolved ($X_{S_{II^*}}$) and flopped ($X_{S_{II^*}}^f$)
  chambers, together with domain-wall and mixed-gluing prepotential invariance under standard Lean
  axioms.

## Main declarations

- `Papers.arxiv_2608_21238.so16WeightLattice`, `fieldTheoryE8Lattice`, `basicFluxTubeWeight`
- `Papers.arxiv_2608_21238.weightMap`, `weightMap_range_eq_so16WeightLattice`,
  `ker_weightMap_eq_span`, `weightMap_dot_eq`, `weightMap_dot_of_mem_affineE8`,
  `weightMap_dot_counterexample`, `weightMap_injOn_e8Submodule`, `weightMap_image_e8Submodule`
- `Papers.arxiv_2608_21238.kahlerClass`, `curveVolume`, `imsPrepotential`,
  `geoPrepotentialResolved`, `geoPrepotentialFlopped`, `imsPrepotential_eq_geoResolved`,
  `imsPrepotential_eq_geoFlopped_sub_const`, `imsPrepotential_domainWall_shift`,
  `imsPrepotential_mixedGluing_invariant`

## Source correspondence

- `G2-SCFT.tex` `\label{eq: field theory fluxes}`, `\label{eq:DWtransn}` (Section 2)
- `G2-SCFT.tex` `\label{eq: correct Kahler form}`,
  `\label{eq: Vol(E) remains constant}` (Section 3.2)
- `G2-SCFT.tex` `\label{eq: N map applied to effective curves}`,
  `\label{eq:E8roots_so16weights}` (Section 3.3)

## Formalization notes

- In `G2-SCFT.tex` line 1308, $N(\alpha) \cdot N(\beta) = -\alpha \cdot \beta$ is written after
  $N : H_2(X_{S_{II^*}}, \mathbb{Z}) \to \Lambda_w(\mathfrak{so}(16))$ without restricting to
  $E^\perp$. On unconstrained classes $\alpha = F, \beta = \Sigma \in I_{1,9}$,
  $N(F) \cdot N(\Sigma) = 0 \neq -1 = -F \cdot \Sigma$ (`weightMap_dot_counterexample`);
  `weightMap_dot_eq` gives the exact identity on $I_{1,9}$ and `weightMap_dot_of_mem_affineE8`
  recovers $N(\alpha) \cdot N(\beta) = -\alpha \cdot \beta$ on all of $E^\perp$.
-/

public section

namespace Papers.arxiv_2608_21238

open scoped BigOperators
open TauCeti

/-! ### 1. The $\mathfrak{so}(16)$ Weight Map and Field-Theory $E_8$ Flux Lattice -/

/-- The $\mathfrak{so}(16)$ ($\mathrm{Spin}(16)$) weight lattice
$\mathbb{Z}^8 \cup (\mathbb{Z} + \frac{1}{2})^8 \subset \mathbb{Q}^8$. -/
def so16WeightLattice : AddSubgroup (Fin 8 → ℚ) where
  carrier := { w | (∀ i, ∃ z : ℤ, w i = z) ∨ (∀ i, ∃ z : ℤ, w i = z + (1 / 2 : ℚ)) }
  zero_mem' := Or.inl fun _ ↦ ⟨0, by simp⟩
  add_mem' := by
    rintro u v (hu | hu) (hv | hv)
    · exact Or.inl fun i ↦
        let ⟨a, ha⟩ := hu i; let ⟨b, hb⟩ := hv i
        ⟨a + b, by simp [ha, hb]⟩
    · exact Or.inr fun i ↦
        let ⟨a, ha⟩ := hu i; let ⟨b, hb⟩ := hv i
        ⟨a + b, by simp only [Pi.add_apply, ha, hb]; push_cast; ring⟩
    · exact Or.inr fun i ↦
        let ⟨a, ha⟩ := hu i; let ⟨b, hb⟩ := hv i
        ⟨a + b, by simp only [Pi.add_apply, ha, hb]; push_cast; ring⟩
    · exact Or.inl fun i ↦
        let ⟨a, ha⟩ := hu i; let ⟨b, hb⟩ := hv i
        ⟨a + b + 1, by simp only [Pi.add_apply, ha, hb]; push_cast; ring⟩
  neg_mem' := by
    rintro u (hu | hu)
    · exact Or.inl fun i ↦ let ⟨a, ha⟩ := hu i; ⟨-a, by simp [ha]⟩
    · exact Or.inr fun i ↦
        let ⟨a, ha⟩ := hu i
        ⟨-a - 1, by simp only [Pi.neg_apply, ha]; push_cast; ring⟩

@[simp]
theorem mem_so16WeightLattice_iff (w : Fin 8 → ℚ) :
    w ∈ so16WeightLattice ↔
      (∀ i, ∃ z : ℤ, w i = z) ∨ (∀ i, ∃ z : ℤ, w i = z + (1 / 2 : ℚ)) := by
  rfl

/-- The field-theory $E_8$ coweight/flux lattice in the $\mathfrak{so}(16)$ Cartan basis: integer
or half-integer octets with even sum. -/
def fieldTheoryE8Lattice : AddSubgroup (Fin 8 → ℚ) where
  carrier := { w | w ∈ so16WeightLattice ∧ ∃ k : ℤ, ∑ i : Fin 8, w i = 2 * (k : ℚ) }
  zero_mem' := ⟨so16WeightLattice.zero_mem, 0, by simp⟩
  add_mem' := by
    rintro u v ⟨hu, ku, hsu⟩ ⟨hv, kv, hsv⟩
    refine ⟨so16WeightLattice.add_mem hu hv, ku + kv, ?_⟩
    simp [Finset.sum_add_distrib, hsu, hsv]; ring
  neg_mem' := by
    rintro u ⟨hu, ku, hsu⟩
    refine ⟨so16WeightLattice.neg_mem hu, -ku, ?_⟩
    simp [hsu]

@[simp]
theorem mem_fieldTheoryE8Lattice_iff (w : Fin 8 → ℚ) :
    w ∈ fieldTheoryE8Lattice ↔
      w ∈ so16WeightLattice ∧ ∃ k : ℤ, ∑ i : Fin 8, w i = 2 * (k : ℚ) := by
  rfl

/-- The basic flux tube vector $\mathcal{F}_{\mathrm{basic}} = (-\frac{1}{2}, \dots, -\frac{1}{2})$.
-/
def basicFluxTubeWeight : Fin 8 → ℚ :=
  fun _ ↦ -(1 / 2 : ℚ)

theorem basicFluxTubeWeight_apply (i : Fin 8) :
    basicFluxTubeWeight i = -(1 / 2 : ℚ) := by
  rfl

theorem basicFluxTubeWeight_mem_fieldTheoryE8Lattice :
    basicFluxTubeWeight ∈ fieldTheoryE8Lattice := by
  refine ⟨Or.inr fun _ ↦ ⟨-1, by norm_num [basicFluxTubeWeight]⟩, -2, ?_⟩
  norm_num [basicFluxTubeWeight]

/-- The representation-theoretic weight homomorphism $N : I_{1,9} \to \mathbb{Q}^8$ sending
$N(F) = 0$, $N(\Sigma) = (-\frac{1}{2}^8)$, and $N(M_i) = -e_i$. -/
noncomputable def weightMap : dp9Lattice →ₗ[ℤ] (Fin 8 → ℚ) where
  toFun x i := -(dp9Coord x 1 : ℚ) / 2 - (dp9Coord x (Fin.natAdd 2 i) : ℚ)
  map_add' x y := by ext i; simp; ring
  map_smul' r x := by ext i; simp; ring

theorem weightMap_apply (x : dp9Lattice) (i : Fin 8) :
    weightMap x i = -(dp9Coord x 1 : ℚ) / 2 - (dp9Coord x (Fin.natAdd 2 i) : ℚ) := by
  rfl

@[simp]
theorem weightMap_rulingFiber : weightMap rulingFiber = 0 := by
  ext i; fin_cases i <;> simp [weightMap_apply]

@[simp]
theorem weightMap_rulingSection : weightMap rulingSection = basicFluxTubeWeight := by
  ext i
  fin_cases i <;> (simp [weightMap_apply, basicFluxTubeWeight_apply]; norm_num)

@[simp]
theorem weightMap_matterCurve (i : Fin 8) :
    weightMap (matterCurve i) = -Pi.single i (1 : ℚ) := by
  ext j; fin_cases i <;> fin_cases j <;> simp [weightMap_apply]

@[simp]
theorem weightMap_rulingFiber_sub_matterCurve (i : Fin 8) :
    weightMap (rulingFiber - matterCurve i) = Pi.single i (1 : ℚ) := by
  simp

@[simp]
theorem weightMap_ellipticFiber : weightMap ellipticFiber = 0 := by
  ext i; fin_cases i <;> simp [weightMap_apply]

@[simp]
theorem weightMap_e8SimpleRoot_zero : weightMap (e8SimpleRoot 0) = basicFluxTubeWeight := by
  rw [e8SimpleRoot_zero]; simp

/-- Surjectivity of $N$ onto the $\mathfrak{so}(16)$ weight lattice
$\Lambda_w(\mathfrak{so}(16))$. -/
theorem weightMap_range_eq_so16WeightLattice :
    (weightMap.toAddMonoidHom).range = so16WeightLattice := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    rcases Int.even_or_odd (dp9Coord x 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; intro i
      refine ⟨-k - dp9Coord x (Fin.natAdd 2 i), ?_⟩
      change weightMap x i = _
      rw [weightMap_apply, hk]; push_cast; ring
    · right; intro i
      refine ⟨-k - 1 - dp9Coord x (Fin.natAdd 2 i), ?_⟩
      change weightMap x i = _
      rw [weightMap_apply, hk]; push_cast; ring
  · rintro (hw | hw)
    · choose z hz using hw
      refine ⟨-∑ i : Fin 8, z i • matterCurve i, ?_⟩
      ext i; simp [hz i, Pi.single_apply]
    · choose z hz using hw
      refine ⟨-rulingSection - ∑ i : Fin 8, z i • matterCurve i, ?_⟩
      ext i; simp [basicFluxTubeWeight_apply, hz i, Pi.single_apply]; ring

/-- The kernel of $N : I_{1,9} \to \mathbb{Q}^8$ is spanned over $\mathbb{Z}$ by $F$ and $E$. -/
theorem ker_weightMap_eq_span :
    LinearMap.ker weightMap = Submodule.span ℤ ({rulingFiber, ellipticFiber} : Set dp9Lattice) := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    have hi : ∀ i : Fin 8, (dp9Coord x (Fin.natAdd 2 i) : ℚ) = -(dp9Coord x 1 : ℚ) / 2 := by
      intro i
      have h0 := congr_fun hx i
      rw [weightMap_apply, Pi.zero_apply] at h0
      linarith
    have hev : 2 ∣ dp9Coord x 1 := by
      have h0 : (dp9Coord x 2 : ℚ) = -(dp9Coord x 1 : ℚ) / 2 := hi 0
      have hmul : (2 * dp9Coord x 2 : ℤ) = -dp9Coord x 1 := by
        exact_mod_cast (by linarith : (2 * (dp9Coord x 2 : ℚ)) = -(dp9Coord x 1 : ℚ))
      exact ⟨-dp9Coord x 2, by linarith⟩
    obtain ⟨k, hk⟩ := hev
    have hmi : ∀ i : Fin 8, dp9Coord x (Fin.natAdd 2 i) = -k := fun i ↦ by
      have hij := hi i
      rw [hk] at hij
      exact_mod_cast (by push_cast at hij ⊢; linarith :
        (dp9Coord x (Fin.natAdd 2 i) : ℚ) = (-k : ℚ))
    have hx_eq : x = (dp9Coord x 0 - 2 * k) • rulingFiber + k • ellipticFiber := by
      apply dp9Coord.injective
      ext j
      have m0 : dp9Coord x 2 = -k := hmi 0
      have m1 : dp9Coord x 3 = -k := hmi 1
      have m2 : dp9Coord x 4 = -k := hmi 2
      have m3 : dp9Coord x 5 = -k := hmi 3
      have m4 : dp9Coord x 6 = -k := hmi 4
      have m5 : dp9Coord x 7 = -k := hmi 5
      have m6 : dp9Coord x 8 = -k := hmi 6
      have m7 : dp9Coord x 9 = -k := hmi 7
      fin_cases j <;> simp [hk, m0, m1, m2, m3, m4, m5, m6, m7] <;> ring
    rw [hx_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · refine Submodule.span_le.mpr ?_
    rintro x (rfl | rfl) <;> simp [LinearMap.mem_ker]

/-- Exact Euclidean dot-product identity for $N(x) \cdot N(y)$ on all of $I_{1,9}$. -/
theorem weightMap_dot_eq (x y : dp9Lattice) :
    (∑ i : Fin 8, weightMap x i * weightMap y i) =
      -(dp9Lattice.integralForm x y : ℚ) +
        (dp9Lattice.integralForm x rulingFiber : ℚ) *
          (dp9Lattice.integralForm y ellipticFiber : ℚ) / 2 +
        (dp9Lattice.integralForm y rulingFiber : ℚ) *
          (dp9Lattice.integralForm x ellipticFiber : ℚ) / 2 := by
  rw [dp9Lattice_integralForm_apply x y, dp9Lattice_integralForm_apply x rulingFiber,
    dp9Lattice_integralForm_apply y ellipticFiber, dp9Lattice_integralForm_apply y rulingFiber,
    dp9Lattice_integralForm_apply x ellipticFiber]
  simp only [weightMap_apply, dp9Coord_rulingFiber, dp9Coord_ellipticFiber, Fin.sum_univ_eight]
  push_cast
  norm_num
  ring

/-- On $E^\perp$ (and hence on $\Lambda_{E_8}$ and $\Lambda_{D_8}$), $N$ reverses the sign of the
intersection pairing: $N(x) \cdot N(y) = -(x \cdot y)$. -/
theorem weightMap_dot_of_mem_affineE8 {x y : dp9Lattice}
    (hx : x ∈ affineE8Submodule) (hy : y ∈ affineE8Submodule) :
    (∑ i : Fin 8, weightMap x i * weightMap y i) = -(dp9Lattice.integralForm x y : ℚ) := by
  rw [mem_affineE8Submodule_iff] at hx hy
  rw [weightMap_dot_eq, hx, hy]
  simp

/-- Counterexample showing that $N(\alpha) \cdot N(\beta) = -\alpha \cdot \beta$ does not hold on
unconstrained elements of $I_{1,9}$ outside $E^\perp$: for $\alpha = F$ and $\beta = \Sigma$,
$N(F) \cdot N(\Sigma) = 0$ whereas $-F \cdot \Sigma = -1$. -/
theorem weightMap_dot_counterexample :
    (∑ i : Fin 8, weightMap rulingFiber i * weightMap rulingSection i) ≠
      -(dp9Lattice.integralForm rulingFiber rulingSection : ℚ) := by
  simp

/-- Restricted to $\Lambda_{E_8}$, the weight homomorphism $N$ is injective (`ker = ⊥`). -/
theorem weightMap_injOn_e8Submodule :
    Set.InjOn weightMap (e8Submodule : Set dp9Lattice) := by
  intro x hx y hy hxy
  have hsub : x - y ∈ e8Submodule := e8Submodule.sub_mem hx hy
  have hker : x - y ∈ LinearMap.ker weightMap := by
    rw [LinearMap.mem_ker, map_sub, hxy, sub_self]
  rw [ker_weightMap_eq_span, Submodule.mem_span_pair] at hker
  obtain ⟨a, b, hab⟩ := hker
  obtain ⟨hE, hσ⟩ := (mem_e8Submodule_iff (x - y)).mp hsub
  rw [← hab] at hE hσ
  have hF0 : dp9Lattice.integralForm rulingFiber zeroSection = 0 := by
    rw [zeroSection_def]; exact integralForm_rulingFiber_matterCurve 0
  have ha2 : 2 * a = 0 := by
    have hE' : a * 2 = 0 := by simpa using hE
    linarith
  have ha : a = 0 := by linarith
  have hb : b = 0 := by simpa [hF0] using hσ
  have h0 : x - y = 0 := by rw [← hab, ha, hb]; simp
  exact sub_eq_zero.mp h0

/-- Restricted to $\Lambda_{E_8}$, $N$ surjects onto `fieldTheoryE8Lattice`. -/
theorem weightMap_image_e8Submodule :
    weightMap '' (e8Submodule : Set dp9Lattice) = (fieldTheoryE8Lattice : Set (Fin 8 → ℚ)) := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hE, _⟩ := (mem_e8Submodule_iff x).mp hx
    refine ⟨?_, ?_⟩
    · rw [← weightMap_range_eq_so16WeightLattice]
      exact ⟨x, rfl⟩
    · rw [dp9Lattice_integralForm_apply] at hE
      simp only [dp9Coord_ellipticFiber, Fin.sum_univ_eight] at hE
      norm_num [Fin.natAdd] at hE
      refine ⟨dp9Coord x 0 - dp9Coord x 1, ?_⟩
      simp only [weightMap_apply, Fin.sum_univ_eight]
      change -(dp9Coord x 1 : ℚ) / 2 - dp9Coord x 2 +
          (-(dp9Coord x 1 : ℚ) / 2 - dp9Coord x 3) +
          (-(dp9Coord x 1 : ℚ) / 2 - dp9Coord x 4) +
          (-(dp9Coord x 1 : ℚ) / 2 - dp9Coord x 5) +
          (-(dp9Coord x 1 : ℚ) / 2 - dp9Coord x 6) +
          (-(dp9Coord x 1 : ℚ) / 2 - dp9Coord x 7) +
          (-(dp9Coord x 1 : ℚ) / 2 - dp9Coord x 8) +
          (-(dp9Coord x 1 : ℚ) / 2 - dp9Coord x 9) =
          2 * ((dp9Coord x 0 - dp9Coord x 1 : ℤ) : ℚ)
      have hE_rat : (2 * dp9Coord x 0 + 2 * dp9Coord x 1 +
          (dp9Coord x 2 + dp9Coord x 3 + dp9Coord x 4 + dp9Coord x 5 +
            dp9Coord x 6 + dp9Coord x 7 + dp9Coord x 8 + dp9Coord x 9) : ℚ) = 0 := by
        exact_mod_cast (by linarith :
          2 * dp9Coord x 0 + 2 * dp9Coord x 1 +
            (dp9Coord x 2 + dp9Coord x 3 + dp9Coord x 4 + dp9Coord x 5 +
              dp9Coord x 6 + dp9Coord x 7 + dp9Coord x 8 + dp9Coord x 9) = 0)
      push_cast at hE_rat ⊢
      linarith
  · rintro ⟨hw, k, hsum⟩
    have hw' : w ∈ (weightMap.toAddMonoidHom).range := by
      rwa [weightMap_range_eq_so16WeightLattice]
    obtain ⟨x₀, rfl⟩ := hw'
    set m := dp9Coord x₀ 2
    set x₁ := x₀ + m • ellipticFiber - m • (2 • rulingFiber)
    have hN₁ : weightMap x₁ = weightMap x₀ := by simp [x₁]
    have hσ₁ : dp9Lattice.integralForm x₁ zeroSection = 0 := by
      rw [dp9Lattice_integralForm_apply]
      simp [x₁, m, Fin.sum_univ_eight]
    have hsum' : ∑ i : Fin 8, weightMap x₁ i = 2 * (k : ℚ) := by rwa [hN₁]
    have hF_coeff :
        ∃ b : ℤ, dp9Lattice.integralForm (x₁ + b • rulingFiber) ellipticFiber = 0 := by
      refine ⟨k - dp9Coord x₁ 0 + dp9Coord x₁ 1, ?_⟩
      rw [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
        integralForm_rulingFiber_ellipticFiber, zsmul_eq_mul, dp9Lattice_integralForm_apply]
      simp only [dp9Coord_ellipticFiber, Fin.sum_univ_eight]
      norm_num [Fin.natAdd]
      simp only [weightMap_apply, Fin.sum_univ_eight] at hsum'
      change -(dp9Coord x₁ 1 : ℚ) / 2 - dp9Coord x₁ 2 +
          (-(dp9Coord x₁ 1 : ℚ) / 2 - dp9Coord x₁ 3) +
          (-(dp9Coord x₁ 1 : ℚ) / 2 - dp9Coord x₁ 4) +
          (-(dp9Coord x₁ 1 : ℚ) / 2 - dp9Coord x₁ 5) +
          (-(dp9Coord x₁ 1 : ℚ) / 2 - dp9Coord x₁ 6) +
          (-(dp9Coord x₁ 1 : ℚ) / 2 - dp9Coord x₁ 7) +
          (-(dp9Coord x₁ 1 : ℚ) / 2 - dp9Coord x₁ 8) +
          (-(dp9Coord x₁ 1 : ℚ) / 2 - dp9Coord x₁ 9) = 2 * (k : ℚ) at hsum'
      have hint :
          -4 * dp9Coord x₁ 1 -
            (dp9Coord x₁ 2 + dp9Coord x₁ 3 + dp9Coord x₁ 4 + dp9Coord x₁ 5 +
              dp9Coord x₁ 6 + dp9Coord x₁ 7 + dp9Coord x₁ 8 + dp9Coord x₁ 9) = 2 * k := by
        exact_mod_cast (by linarith :
          (-4 * (dp9Coord x₁ 1 : ℚ) -
            (dp9Coord x₁ 2 + dp9Coord x₁ 3 + dp9Coord x₁ 4 + dp9Coord x₁ 5 +
              dp9Coord x₁ 6 + dp9Coord x₁ 7 + dp9Coord x₁ 8 + dp9Coord x₁ 9 : ℚ)) = 2 * (k : ℚ))
      linarith
    obtain ⟨b, hb⟩ := hF_coeff
    refine ⟨x₁ + b • rulingFiber, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_e8Submodule_iff]
      refine ⟨hb, ?_⟩
      have hF0 : dp9Lattice.integralForm rulingFiber zeroSection = 0 := by
        rw [zeroSection_def]; exact integralForm_rulingFiber_matterCurve 0
      simp [hσ₁, hF0]
    · simp [hN₁]

/-! ### 2. Kähler Class, Curve Volumes, and IMS vs. Geometric Prepotentials -/

/-- Instanton particle mass parameter
$m_\lambda^0 = \frac{1}{2} m_{\mathrm{KK}} - \frac{1}{2} \sum_{i=1}^8 m_i$. -/
@[expose]
noncomputable def instantonMass (mKK : ℝ) (m : Fin 8 → ℝ) : ℝ :=
  mKK / 2 - (∑ i : Fin 8, m i) / 2

theorem instantonMass_def (mKK : ℝ) (m : Fin 8 → ℝ) :
    instantonMass mKK m = mKK / 2 - (∑ i : Fin 8, m i) / 2 := by
  rfl

/-- Real intersection pairing on $I_{1,9} \otimes \mathbb{R} \simeq (\mathrm{Fin}\ 10 \to
\mathbb{R})$. -/
@[expose]
noncomputable def realIntersection (u v : Fin 10 → ℝ) : ℝ :=
  u 0 * v 1 + u 1 * v 0 - ∑ i : Fin 8, u (Fin.natAdd 2 i) * v (Fin.natAdd 2 i)

theorem realIntersection_def (u v : Fin 10 → ℝ) :
    realIntersection u v =
      u 0 * v 1 + u 1 * v 0 - ∑ i : Fin 8, u (Fin.natAdd 2 i) * v (Fin.natAdd 2 i) := by
  rfl

/-- Real embedding of a lattice class $C \in I_{1,9}$ into `Fin 10 → ℝ`. -/
noncomputable def toRealClass (C : dp9Lattice) : Fin 10 → ℝ :=
  fun j ↦ (dp9Coord C j : ℝ)

@[simp]
theorem toRealClass_apply (C : dp9Lattice) (j : Fin 10) :
    toRealClass C j = (dp9Coord C j : ℝ) := by
  rfl

/-- The Kähler form $J = 2\phi \Sigma + (2\phi + m_\lambda^0) F + \sum_{i=1}^8 (m_i - \phi) M_i$
on $X_{S_{II^*}}$. -/
@[expose]
noncomputable def kahlerClass (φ mlambda : ℝ) (m : Fin 8 → ℝ) : Fin 10 → ℝ :=
  fun j ↦
    if _ : j.val = 0 then 2 * φ + mlambda
    else if _ : j.val = 1 then 2 * φ
    else m ⟨j.val - 2, by omega⟩ - φ

theorem kahlerClass_apply (φ mlambda : ℝ) (m : Fin 8 → ℝ) (j : Fin 10) :
    kahlerClass φ mlambda m j =
      if _ : j.val = 0 then 2 * φ + mlambda
      else if _ : j.val = 1 then 2 * φ
      else m ⟨j.val - 2, by omega⟩ - φ := by
  rfl

/-- Volume $\mathrm{Vol}(C) = J \cdot C$ of a curve class $C \in I_{1,9}$. -/
@[expose]
noncomputable def curveVolume (J : Fin 10 → ℝ) (C : dp9Lattice) : ℝ :=
  realIntersection J (toRealClass C)

theorem curveVolume_def (J : Fin 10 → ℝ) (C : dp9Lattice) :
    curveVolume J C = realIntersection J (toRealClass C) := by
  rfl

@[simp]
theorem curveVolume_rulingFiber (φ mlambda : ℝ) (m : Fin 8 → ℝ) :
    curveVolume (kahlerClass φ mlambda m) rulingFiber = 2 * φ := by
  simp [curveVolume, realIntersection, kahlerClass, Fin.sum_univ_eight]

@[simp]
theorem curveVolume_matterCurve (φ mlambda : ℝ) (m : Fin 8 → ℝ) (i : Fin 8) :
    curveVolume (kahlerClass φ mlambda m) (matterCurve i) = φ - m i := by
  fin_cases i <;>
    simp [curveVolume, realIntersection, kahlerClass, Fin.sum_univ_eight]

@[simp]
theorem curveVolume_rulingFiber_sub_matterCurve (φ mlambda : ℝ) (m : Fin 8 → ℝ) (i : Fin 8) :
    curveVolume (kahlerClass φ mlambda m) (rulingFiber - matterCurve i) = φ + m i := by
  fin_cases i <;>
    simp [curveVolume, realIntersection, kahlerClass, Fin.sum_univ_eight] <;> ring

/-- Constant volume $\mathrm{Vol}(E) = m_{\mathrm{KK}}$ of the elliptic fiber. -/
@[simp]
theorem curveVolume_ellipticFiber (φ mKK : ℝ) (m : Fin 8 → ℝ) :
    curveVolume (kahlerClass φ (instantonMass mKK m) m) ellipticFiber = mKK := by
  simp [curveVolume, realIntersection, kahlerClass, instantonMass, Fin.sum_univ_eight]
  ring

@[simp]
theorem curveVolume_e8SimpleRoot_zero (φ mlambda : ℝ) (m : Fin 8 → ℝ) :
    curveVolume (kahlerClass φ mlambda m) (e8SimpleRoot 0) = mlambda := by
  rw [e8SimpleRoot_zero]
  simp [curveVolume, realIntersection, kahlerClass, Fin.sum_univ_eight]

/-- The 5d $\mathcal{N}=1$ Intriligator–Morrison–Seiberg prepotential
$\mathcal{F}_{\mathrm{IMS}} = \frac{m_{\mathrm{KK}}}{2}\phi^2 + \frac{4}{3}\phi^3
- \frac{1}{12}\sum_{i=1}^8 (|\phi + m_i|^3 + |-\phi + m_i|^3)$. -/
noncomputable def imsPrepotential (φ mKK : ℝ) (m : Fin 8 → ℝ) : ℝ :=
  mKK / 2 * φ ^ 2 + 4 / 3 * φ ^ 3 -
    (1 / 12 : ℝ) * ∑ i : Fin 8, (|φ + m i| ^ 3 + |-φ + m i| ^ 3)

/-- The $\phi$-dependent geometric prepotential $-\frac{1}{6}\int_{X_{S_{II^*}}} J^3$ in the
resolved phase $\phi \pm m_i \ge 0$. -/
noncomputable def geoPrepotentialResolved (φ mKK : ℝ) (m : Fin 8 → ℝ) : ℝ :=
  (instantonMass mKK m + (∑ i : Fin 8, m i) / 2) * φ ^ 2 -
    φ / 2 * ∑ i : Fin 8, m i ^ 2

/-- The $\phi$-dependent geometric prepotential $-\frac{1}{6}\int_{X_{S_{II^*}}^f} J^3$ in the
flopped phase $-m_i \le \phi \le m_i$. -/
noncomputable def geoPrepotentialFlopped (φ mKK : ℝ) (m : Fin 8 → ℝ) : ℝ :=
  4 / 3 * φ ^ 3 + instantonMass mKK m * φ ^ 2

/-- In the resolved chamber $\phi + m_i \ge 0$ and $\phi - m_i \ge 0$, the IMS prepotential
equals `geoPrepotentialResolved` identically. -/
theorem imsPrepotential_eq_geoResolved {φ mKK : ℝ} {m : Fin 8 → ℝ}
    (hplus : ∀ i, 0 ≤ φ + m i) (hminus : ∀ i, 0 ≤ φ - m i) :
    imsPrepotential φ mKK m = geoPrepotentialResolved φ mKK m := by
  have habs : ∀ i : Fin 8,
      |φ + m i| ^ 3 + |-φ + m i| ^ 3 = 2 * φ ^ 3 + 6 * φ * m i ^ 2 := by
    intro i
    have h1 : |φ + m i| = φ + m i := abs_of_nonneg (hplus i)
    have h2 : |-φ + m i| = φ - m i := by
      rw [show -φ + m i = -(φ - m i) by ring, abs_neg, abs_of_nonneg (hminus i)]
    rw [h1, h2]; ring
  simp only [imsPrepotential, geoPrepotentialResolved, instantonMass, habs, Fin.sum_univ_eight]
  ring

/-- In the flopped gauge-theory chamber $-m_i \le \phi \le m_i$, the IMS prepotential agrees with
`geoPrepotentialFlopped` up to the $\phi$-independent term $-\frac{1}{6}\sum_{i=1}^8 m_i^3$. -/
theorem imsPrepotential_eq_geoFlopped_sub_const {φ mKK : ℝ} {m : Fin 8 → ℝ}
    (hplus : ∀ i, 0 ≤ φ + m i) (hupper : ∀ i, φ ≤ m i) :
    imsPrepotential φ mKK m =
      geoPrepotentialFlopped φ mKK m - (1 / 6 : ℝ) * ∑ i : Fin 8, m i ^ 3 := by
  have habs : ∀ i : Fin 8,
      |φ + m i| ^ 3 + |-φ + m i| ^ 3 = 2 * m i ^ 3 + 6 * m i * φ ^ 2 := by
    intro i
    have h1 : |φ + m i| = φ + m i := abs_of_nonneg (hplus i)
    have h2 : |-φ + m i| = m i - φ := by
      rw [show -φ + m i = m i - φ by ring, abs_of_nonneg (sub_nonneg.mpr (hupper i))]
    rw [h1, h2]; ring
  simp only [imsPrepotential, geoPrepotentialFlopped, instantonMass, habs, Fin.sum_univ_eight]
  ring

/-- Invariance of $\mathcal{F}_{\mathrm{IMS}}$ up to a $\phi$-independent shift under the
S-duality domain-wall transformation $(m_\lambda, \phi, m_i) \mapsto (-m_\lambda,
\phi + \frac{m_\lambda}{2}, m_i + \frac{m_\lambda}{2})$. -/
theorem imsPrepotential_domainWall_shift {φ mKK : ℝ} {m : Fin 8 → ℝ}
    (hplus : ∀ i, 0 ≤ φ + m i) (hupper : ∀ i, φ ≤ m i)
    (hplus' : ∀ i, 0 ≤ φ + m i + instantonMass mKK m) :
    let ml := instantonMass mKK m
    let m' : Fin 8 → ℝ := fun i ↦ m i + ml / 2
    imsPrepotential (φ + ml / 2) mKK m' - imsPrepotential φ mKK m =
      -(1 / 12 : ℝ) * ml ^ 3 - (1 / 6 : ℝ) * ∑ i : Fin 8, (m' i ^ 3 - m i ^ 3) := by
  intro ml m'
  have hmKK' : instantonMass mKK m' = -ml := by
    simp only [instantonMass, m', ml, Fin.sum_univ_eight]; ring
  have hupper' : ∀ i, φ + ml / 2 ≤ m' i := fun i ↦ by simp [m']; linarith [hupper i]
  have hplus'' : ∀ i, 0 ≤ (φ + ml / 2) + m' i := fun i ↦ by
    simp only [m']; linarith [hplus' i]
  rw [imsPrepotential_eq_geoFlopped_sub_const hplus'' hupper',
    imsPrepotential_eq_geoFlopped_sub_const hplus hupper]
  simp only [geoPrepotentialFlopped, hmKK', Finset.sum_sub_distrib]
  ring

/-- Exact invariance of $\mathcal{F}_{\mathrm{IMS}}$ across all $\phi \in \mathbb{R}$ under the
mixed-gluing transformation $m_i \mapsto -m_i$ ($i \le 2n$), $m_i \mapsto m_i$ ($i > 2n$),
$m_\lambda \mapsto m_\lambda + \sum_{i=1}^{2n} m_i$ preserving $m_{\mathrm{KK}}$. -/
theorem imsPrepotential_mixedGluing_invariant (n : Fin 5) (φ mKK : ℝ) (m : Fin 8 → ℝ) :
    let m' : Fin 8 → ℝ := fun i ↦ if i.val < 2 * n.val then -m i else m i
    instantonMass mKK m' =
        instantonMass mKK m + ∑ i ∈ Finset.univ.filter (fun i : Fin 8 ↦ i.val < 2 * n.val), m i ∧
      imsPrepotential φ mKK m' = imsPrepotential φ mKK m := by
  intro m'
  constructor
  · fin_cases n <;>
      simp [instantonMass, m', Finset.sum_filter, Fin.sum_univ_eight] <;> ring
  · simp only [imsPrepotential]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [m']
    split_ifs with h
    · have h1 : |φ + -m i| = |-φ + m i| := by
        rw [show φ + -m i = -(-φ + m i) by ring, abs_neg]
      have h2 : |-φ + -m i| = |φ + m i| := by
        rw [show -φ + -m i = -(φ + m i) by ring, abs_neg]
      rw [h1, h2, add_comm]
    · rfl

end Papers.arxiv_2608_21238
