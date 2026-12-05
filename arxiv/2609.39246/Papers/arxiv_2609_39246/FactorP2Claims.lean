module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengmao He, "The product of two Scott sober complete lattices is not always Scott sober",
arXiv:2609.39246 (2026), https://arxiv.org/abs/2609.39246. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_39246.Construction
public import Papers.arxiv_2609_39246.ScottSobrietyTransfer

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Topology.Constructions

/-!
# Reduction of Scott Sobriety of $\Sigma \Gamma P_2$ to Level-Bounded Subsets of $B$

This module formalizes Claims 1–4 and 6–8 in the proof of Theorem 4.11 of Zhengmao He,
"The product of two Scott sober complete lattices is not always Scott sober" (`arXiv:2609.39246`,
lines 1056–1317):

- **Level decomposition of $B$**: `levelSetB k` ($L_k$) and `leLevelSetB n` ($B_{\le n}$), with
  Scott-closedness `isClosed_withScott_leLevelSetB`.
- **Claim 1**: For any proper Scott-closed subset $U \subseteq P_2$ with $\top_2 \notin U$,
  $V = U \cap B$ is Scott-closed in $B$ (`isClosed_withScott_basePart`), Scott-open in $U$
  (`isOpen_scott_baseSubU`), and satisfies $N(U) \subseteq V$ (`nonPrincipalSups_subset_baseSubU`).
- **Claim 2** (`finite_levelWitnessSet`): For each level $k \in \mathbb{N}$, the witness index set
  $J_k = \{j \in \mathbb{N} \mid \exists m \in E_j,\ T(m, k) \in V\}$ is finite.
- **Claim 3** (`isClosed_withScott_hullSetV`, `closure_tailSetV_subset_hullSetV`,
  `hullSetB_subset_biUnion_levelSetB`): For $N \ge 2$, the hull
  $H_N = \mathord{\downarrow}_V T_N \cup \mathord{\downarrow}_V S_N$ is Scott-closed in $V$,
  contains $\overline{(T_N)}_{\Sigma V}$, and lies inside $V \cap \bigcup_{k \ge N - 2} L_k$.
- **Claim 4** (`isOpen_scott_openSliceU`, `biUnion_openSliceU_eq_baseSubU`): For $N \ge 2$,
  $Z_N = V \setminus \overline{(T_N)}_{\Sigma V}$ is Scott-open in $U$ and
  $\bigcup_{N \ge 2} Z_N = V$.
- **Claims 6–8** (`quasiSober_gamma_dcpoP2_of_levelSober`): If $\Sigma \Gamma W$ is sober for
  every Scott-closed $W \subseteq B_{\le n}$, then $\Sigma \Gamma P_2$ is sober.

## Source correspondence

- `arXiv:2609.39246`
  `The_product_of_wo_Scott_sober_complete_lattices_is_not_always_Scott_sober_.tex`:
  Section "Main Results", Proof of Theorem 4.11, Claims 1–4 and 6–8 (compiled lines 1056–1317).

## Formalization Notes

None.
-/

public section

open Set TopologicalSpace Topology

namespace Papers.arxiv_2609_39246

/-! ### 1. Level Sets `levelSetB` and Truncations `leLevelSetB` of `BaseB` -/

/-- The `k`-th level slice $L_k = \{b \in B \mid b.\mathrm{snd} = k\}$ of `BaseB`. -/
@[expose] def levelSetB (k : ℕ) : Set BaseB := {b : BaseB | b.snd = k}

/-- Unfolding equation for `levelSetB`. -/
theorem levelSetB_def (k : ℕ) : levelSetB k = {b : BaseB | b.snd = k} := rfl

@[simp, grind =] theorem mem_levelSetB_iff {k : ℕ} {b : BaseB} : b ∈ levelSetB k ↔ b.snd = k :=
  Iff.rfl

/-- The truncated base set $B_{\le n} = \{b \in B \mid b.\mathrm{snd} \le n\}$ of `BaseB`. -/
@[expose] def leLevelSetB (n : ℕ) : Set BaseB := {b : BaseB | b.snd ≤ n}

/-- Unfolding equation for `leLevelSetB`. -/
theorem leLevelSetB_def (n : ℕ) : leLevelSetB n = {b : BaseB | b.snd ≤ n} := rfl

@[simp, grind =] theorem mem_leLevelSetB_iff {n : ℕ} {b : BaseB} : b ∈ leLevelSetB n ↔ b.snd ≤ n :=
  Iff.rfl

/-- Distinct level slices `levelSetB k` are pairwise disjoint. -/
theorem pairwiseDisjoint_levelSetB : Pairwise (fun i j ↦ Disjoint (levelSetB i) (levelSetB j)) := by
  intro i j hij
  rw [disjoint_left]
  intro b hbi hbj
  exact hij (hbi.symm.trans hbj)

/-- The level slices `levelSetB k` cover `BaseB`. -/
theorem iUnion_levelSetB : (⋃ k : ℕ, levelSetB k) = univ := by
  ext b
  simp

/-- `leLevelSetB n` is the union of `levelSetB k` over `k ≤ n`. -/
theorem leLevelSetB_eq_biUnion_levelSetB (n : ℕ) : leLevelSetB n = ⋃ k ≤ n, levelSetB k := by
  ext b
  simp [eq_comm]

/-- Each level slice `levelSetB k` is closed under directed least upper bounds in `BaseB`. -/
theorem directedSupClosed_levelSetB (k : ℕ) {D : Set BaseB} (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≤ ·) D) {u : BaseB} (hu : IsLUB D u) (hDsub : D ⊆ levelSetB k) :
    u ∈ levelSetB k := by
  by_cases hg : ∃ g, IsGreatest D g
  · obtain ⟨g, hgt⟩ := hg
    rw [hu.unique hgt.isLUB]
    exact hDsub hgt.1
  · obtain ⟨m, n, _, hcases, hLUB, _⟩ := directedOn_no_greatest_baseB hDne hDdir hg
    rw [hu.unique hLUB]
    obtain ⟨d₀, hd₀⟩ := hDne
    have hd₀_eq : d₀.snd = n := by
      rcases hcases with ⟨h1, _⟩ | ⟨h1, _, _⟩
      · obtain ⟨k₀, rfl⟩ := h1 d₀ hd₀; rfl
      · obtain ⟨w₀, rfl⟩ := h1 d₀ hd₀; rfl
    have hnk : n = k := hd₀_eq.symm.trans (hDsub hd₀)
    simp [hnk]

/-- Each truncated base set $B_{\le n}$ is Scott-closed in `BaseB`. -/
theorem isClosed_withScott_leLevelSetB (n : ℕ) :
    IsClosed (WithScott.ofScott ⁻¹' leLevelSetB n) := by
  rw [isClosed_withScott_iff]
  refine ⟨fun x y hyx hx ↦ (BaseB.snd_le_of_le hyx).trans hx, ?_⟩
  intro D hDne hDdir u hu hDsub
  by_cases hg : ∃ g, IsGreatest D g
  · obtain ⟨g, hgt⟩ := hg
    rw [hu.unique hgt.isLUB]
    exact hDsub hgt.1
  · obtain ⟨m, ℓ, _, hcases, hLUB, _⟩ := directedOn_no_greatest_baseB hDne hDdir hg
    rw [hu.unique hLUB]
    obtain ⟨d₀, hd₀⟩ := hDne
    have hd₀_eq : d₀.snd = ℓ := by
      rcases hcases with ⟨h1, _⟩ | ⟨h1, _, _⟩
      · obtain ⟨k₀, rfl⟩ := h1 d₀ hd₀; rfl
      · obtain ⟨w₀, rfl⟩ := h1 d₀ hd₀; rfl
    have hℓ : ℓ ≤ n := hd₀_eq ▸ hDsub hd₀
    simpa using hℓ

/-! ### 2. Base Slice `V = U ∩ B` and Claim 1 -/

/-- The preimage `basePart U = {b : BaseB | DcpoP2.base b ∈ U}` representing $V = U \cap B$
inside `BaseB`. -/
@[expose] def basePart (U : Set DcpoP2) : Set BaseB := {b : BaseB | DcpoP2.base b ∈ U}

/-- Unfolding equation for `basePart`. -/
theorem basePart_def (U : Set DcpoP2) : basePart U = {b : BaseB | DcpoP2.base b ∈ U} := rfl

@[simp, grind =] theorem mem_basePart_iff {U : Set DcpoP2} {b : BaseB} :
    b ∈ basePart U ↔ DcpoP2.base b ∈ U := Iff.rfl

/-- The image of `B` inside the subtype `U : Set DcpoP2`. -/
@[expose] def baseSubU (U : Set DcpoP2) : Set U := {u : U | ∃ b : BaseB, u.1 = DcpoP2.base b}

/-- Unfolding equation for `baseSubU`. -/
theorem baseSubU_def (U : Set DcpoP2) :
    baseSubU U = {u : U | ∃ b : BaseB, u.1 = DcpoP2.base b} := rfl

@[simp, grind =] theorem mem_baseSubU_iff {U : Set DcpoP2} {u : U} :
    u ∈ baseSubU U ↔ ∃ b : BaseB, u.1 = DcpoP2.base b := Iff.rfl

/-- Canonical order isomorphism between `basePart U` and `baseSubU U`. -/
@[expose] noncomputable def basePartOrderIsoBaseSubU (U : Set DcpoP2) :
    basePart U ≃o baseSubU U where
  toFun b := ⟨⟨DcpoP2.base b.1, b.2⟩, ⟨b.1, rfl⟩⟩
  invFun u := ⟨u.2.choose, show DcpoP2.base u.2.choose ∈ U from u.2.choose_spec ▸ u.1.2⟩
  left_inv b := by
    apply Subtype.ext
    exact (DcpoP2.base.inj (⟨b.1, rfl⟩ : ∃ b', DcpoP2.base b.1 = DcpoP2.base b').choose_spec).symm
  right_inv u := by
    ext
    exact u.2.choose_spec.symm
  map_rel_iff' := Iff.rfl

@[simp] theorem basePartOrderIsoBaseSubU_apply (U : Set DcpoP2) (b : basePart U) :
    ((basePartOrderIsoBaseSubU U b : baseSubU U) : U).1 = DcpoP2.base b.1 := by
  change ((basePartOrderIsoBaseSubU U).toFun b : U).1 = DcpoP2.base b.1
  rfl

/-- **Claim 1 (part 1)** (`arxiv:2609.39246`, line 1072): If $U$ is Scott-closed in $P_2$, then
$V = U \cap B$ is Scott-closed in $B$. -/
theorem isClosed_withScott_basePart {U : Set DcpoP2} (hU : IsClosed (WithScott.ofScott ⁻¹' U)) :
    IsClosed (WithScott.ofScott ⁻¹' basePart U) := by
  have hUlow : IsLowerSet U := (isClosed_withScott_iff.mp hU).1
  have hUdsc := (isClosed_withScott_iff.mp hU).2
  rw [isClosed_withScott_iff]
  refine ⟨fun x y hyx hy ↦ hUlow ((DcpoP2.base_le_base_iff _ _).mpr hyx) hy, ?_⟩
  intro D hDne hDdir u hu hDsub
  have himg_ne : (DcpoP2.base '' D).Nonempty := hDne.image DcpoP2.base
  have himg_dir : DirectedOn (· ≤ ·) (DcpoP2.base '' D) := directedOn_image.mpr hDdir
  have himg_lub : IsLUB (DcpoP2.base '' D) (DcpoP2.base u) := (base_isLUB_iff_p2 hDne).mpr hu
  exact hUdsc himg_ne himg_dir himg_lub (by rintro _ ⟨b, hb, rfl⟩; exact hDsub hb)

private lemma mem_baseSubU_of_directed_no_greatest {U : Set DcpoP2}
    (hU : IsClosed (WithScott.ofScott ⁻¹' U)) (htop : DcpoP2.top ∉ U)
    {D : Set U} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D)
    {u : U} (hu : IsLUB D u) (hnog : ¬ ∃ g, IsGreatest D g) :
    u ∈ baseSubU U ∧ (D ∩ baseSubU U).Nonempty := by
  let D' : Set DcpoP2 := (Subtype.val : U → DcpoP2) '' D
  have hD'ne : D'.Nonempty := hDne.image Subtype.val
  have hD'dir : DirectedOn (· ≤ ·) D' := directedOn_image.mpr hDdir
  have hD'nog : ¬ ∃ g, IsGreatest D' g := by
    rintro ⟨g, ⟨d, hdD, rfl⟩, hgmax⟩
    exact hnog ⟨d, hdD, fun x hx ↦ hgmax ⟨x, hx, rfl⟩⟩
  rcases directedOn_no_greatest_p2 hD'ne hD'dir hD'nog with
    ⟨D_B, m, n, hDBne, _, hD'eq, _, hD'lub⟩ | ⟨_, _, _, _, _, hub⟩
  · have htopB_U : DcpoP2.base (BaseB.topAt m n) ∈ U :=
      (isClosed_withScott_iff.mp hU).2 hD'ne hD'dir hD'lub (by rintro _ ⟨d, _, rfl⟩; exact d.2)
    have hu_lub : IsLUB D ⟨DcpoP2.base (BaseB.topAt m n), htopB_U⟩ :=
      ⟨fun d hd ↦ hD'lub.1 ⟨d, hd, rfl⟩,
       fun b hb ↦ hD'lub.2 (by rintro _ ⟨d, hd, rfl⟩; exact hb hd)⟩
    have hueq : u = ⟨DcpoP2.base (BaseB.topAt m n), htopB_U⟩ := hu.unique hu_lub
    obtain ⟨b₀, hb₀⟩ := hDBne
    have hb₀_D' : DcpoP2.base b₀ ∈ D' := hD'eq ▸ mem_image_of_mem DcpoP2.base hb₀
    obtain ⟨d₀, hd₀D, hd₀eq⟩ := hb₀_D'
    exact ⟨⟨BaseB.topAt m n, congrArg Subtype.val hueq⟩, ⟨d₀, hd₀D, ⟨b₀, hd₀eq⟩⟩⟩
  · exfalso
    have hutop : u.1 = DcpoP2.top := hub u.1 (by rintro _ ⟨d, hd, rfl⟩; exact hu.1 hd)
    exact htop (hutop ▸ u.2)

/-- **Claim 1 (part 2)** (`arxiv:2609.39246`, line 1072): If $U$ is Scott-closed in $P_2$ and
$\top_2 \notin U$, then $V = U \cap B$ is Scott-open in $U$. -/
theorem isOpen_scott_baseSubU {U : Set DcpoP2} (hU : IsClosed (WithScott.ofScott ⁻¹' U))
    (htop : DcpoP2.top ∉ U) : IsOpen[scott U univ] (baseSubU U) := by
  rw [isOpen_scott_iff]
  refine ⟨?_, ?_⟩
  · rintro u₁ u₂ h₁₂ ⟨b₁, hb₁⟩
    cases hu₂ : u₂.1 with
    | top => exact absurd (hu₂ ▸ u₂.2) htop
    | base b₂ => exact ⟨b₂, hu₂⟩
    | chain g n k =>
      have hle : u₁.1 ≤ u₂.1 := h₁₂
      rw [hb₁, hu₂] at hle
      exact absurd hle (DcpoP2.not_base_le_chain _ _ _ _)
  · intro D hDne hDdir u hu huV
    by_cases hg : ∃ g, IsGreatest D g
    · obtain ⟨g, hgt⟩ := hg
      have hug : u = g := hu.unique hgt.isLUB
      exact ⟨g, hgt.1, hug ▸ huV⟩
    · exact (mem_baseSubU_of_directed_no_greatest hU htop hDne hDdir hu hg).2

/-- **Claim 1 (part 3)** (`arxiv:2609.39246`, line 1072): If $U$ is Scott-closed in $P_2$ and
$\top_2 \notin U$, then every non-principal directed supremum of $U$ lies in $V = U \cap B$. -/
theorem nonPrincipalSups_subset_baseSubU {U : Set DcpoP2}
    (hU : IsClosed (WithScott.ofScott ⁻¹' U)) (htop : DcpoP2.top ∉ U) :
    nonPrincipalSups U ⊆ baseSubU U := by
  intro u hu
  rcases mem_nonPrincipalSups_iff.mp hu with ⟨D, hDne, hDdir, hu, hunotD⟩
  have hnog : ¬ ∃ g, IsGreatest D g := by
    rintro ⟨g, hgt⟩
    exact hunotD ((hu.unique hgt.isLUB) ▸ hgt.1)
  exact (mem_baseSubU_of_directed_no_greatest hU htop hDne hDdir hu hnog).1

/-! ### 3. Finiteness of Level Witness Sets $J_k$ (Claim 2) -/

/-- The witness index set $J_k = \{j \in \mathbb{N} \mid \exists m \in E_j,\ T(m, k) \in V\}$
at level $k$. -/
@[expose] def levelWitnessSet (U : Set DcpoP2) (k : ℕ) : Set ℕ :=
  {j : ℕ | ∃ m ∈ E j, DcpoP2.base (BaseB.topAt m k) ∈ U}

/-- Unfolding equation for `levelWitnessSet`. -/
theorem levelWitnessSet_def (U : Set DcpoP2) (k : ℕ) :
    levelWitnessSet U k = {j : ℕ | ∃ m ∈ E j, DcpoP2.base (BaseB.topAt m k) ∈ U} := rfl

@[simp, grind =] theorem mem_levelWitnessSet_iff {U : Set DcpoP2} {k j : ℕ} :
    j ∈ levelWitnessSet U k ↔ ∃ m ∈ E j, DcpoP2.base (BaseB.topAt m k) ∈ U := Iff.rfl

/-- **Claim 2** (`arxiv:2609.39246`, line 1090): For every $k \in \mathbb{N}$, the index set $J_k$
is finite. -/
theorem finite_levelWitnessSet {U : Set DcpoP2} (hU : IsClosed (WithScott.ofScott ⁻¹' U))
    (htop : DcpoP2.top ∉ U) (k : ℕ) : (levelWitnessSet U k).Finite := by
  classical
  by_contra hinf
  have hJinf : (levelWitnessSet U k).Infinite := hinf
  let gFun : ℕ → ℕ := fun j ↦
    if hj : j ∈ levelWitnessSet U k then Classical.choose hj else (E_nonempty j).some
  have hgMem : ∀ j : ℕ, gFun j ∈ E j := fun j ↦ by
    dsimp [gFun]
    split_ifs with hj
    · exact (Classical.choose_spec hj).1
    · exact (E_nonempty j).some_mem
  let g : Chi := ⟨gFun, hgMem⟩
  have hgU : ∀ j ∈ levelWitnessSet U k, DcpoP2.base (BaseB.topAt (g.1 j) k) ∈ U := by
    intro j hj
    have hspec : gFun j ∈ E j ∧ DcpoP2.base (BaseB.topAt (gFun j) k) ∈ U := by
      simp only [gFun, hj, ↓reduceDIte]
      exact Classical.choose_spec hj
    exact hspec.2
  have hUlow : IsLowerSet U := (isClosed_withScott_iff.mp hU).1
  have hchainU : ∀ n : ℕ, DcpoP2.chain g n k ∈ U := by
    intro n
    obtain ⟨jn, hjnJ, hnjn⟩ := Set.Infinite.exists_gt hJinf n
    have hle : DcpoP2.chain g n k ≤ DcpoP2.base (BaseB.topAt (g.1 jn) k) :=
      ⟨jn, hnjn.le, rfl⟩
    exact hUlow hle (hgU jn hjnJ)
  let C : Set DcpoP2 := range (fun n : ℕ ↦ DcpoP2.chain g n k)
  have hCne : C.Nonempty := ⟨DcpoP2.chain g 0 k, 0, rfl⟩
  have hCdir : DirectedOn (· ≤ ·) C := by
    rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
    refine ⟨DcpoP2.chain g (max n₁ n₂) k, ⟨max n₁ n₂, rfl⟩, ?_, ?_⟩
    · exact ⟨rfl, rfl, le_max_left n₁ n₂⟩
    · exact ⟨rfl, rfl, le_max_right n₁ n₂⟩
  have hClub : IsLUB C DcpoP2.top := by
    refine ⟨fun _ _ ↦ le_top, fun u hu ↦ ?_⟩
    cases u with
    | top => exact le_rfl
    | chain g' p r =>
      have hle := hu ⟨p + 1, rfl⟩
      exact absurd hle.2.2 (by omega)
    | base b =>
      exfalso
      obtain ⟨m₀, _, rfl⟩ := hu ⟨0, rfl⟩
      obtain ⟨m₁, hm₁, heq⟩ := hu ⟨m₀ + 1, rfl⟩
      have hgm : g.1 m₀ = g.1 m₁ := (BaseB.topAt_inj.mp heq).1
      exact Set.disjoint_left.mp (disjoint_E (by omega : m₀ ≠ m₁)) (g.2 m₀) (hgm ▸ g.2 m₁)
  have htop_mem : DcpoP2.top ∈ U :=
    (isClosed_withScott_iff.mp hU).2 hCne hCdir hClub (by rintro _ ⟨n, rfl⟩; exact hchainU n)
  exact htop htop_mem

/-! ### 4. Tail Sets $T_N$, Hulls $H_N$, and Claim 3 -/

/-- The tail slice $T_N = V \cap \bigcup_{k \ge N} L_k$ inside `BaseB`. -/
@[expose] def tailSetB (U : Set DcpoP2) (N : ℕ) : Set BaseB :=
  basePart U ∩ ⋃ (k : ℕ) (_ : N ≤ k), levelSetB k

/-- Unfolding equation for `tailSetB`. -/
theorem tailSetB_def (U : Set DcpoP2) (N : ℕ) :
    tailSetB U N = basePart U ∩ ⋃ (k : ℕ) (_ : N ≤ k), levelSetB k := rfl

@[simp, grind =] theorem mem_tailSetB_iff {U : Set DcpoP2} {N : ℕ} {b : BaseB} :
    b ∈ tailSetB U N ↔ b ∈ basePart U ∧ N ≤ b.snd := by
  simp [tailSetB, eq_comm]

/-- The tail slice $T_N$ inside the subtype `basePart U`. -/
@[expose] def tailSetV (U : Set DcpoP2) (N : ℕ) : Set (basePart U) :=
  {v : basePart U | v.1 ∈ tailSetB U N}

/-- Unfolding equation for `tailSetV`. -/
theorem tailSetV_def (U : Set DcpoP2) (N : ℕ) :
    tailSetV U N = {v : basePart U | v.1 ∈ tailSetB U N} := rfl

@[simp, grind =] theorem mem_tailSetV_iff {U : Set DcpoP2} {N : ℕ} {v : basePart U} :
    v ∈ tailSetV U N ↔ N ≤ v.1.snd := by
  simp [tailSetV]

/-- The finite set $K_N = \{\delta \in \Delta \mid \exists m \in i(\delta),\ T(m, N) \in V\}$. -/
@[expose] def witnessDeltaSet (U : Set DcpoP2) (N : ℕ) : Set Delta :=
  {δ : Delta | ∃ m ∈ iSet δ, DcpoP2.base (BaseB.topAt m N) ∈ U}

/-- Unfolding equation for `witnessDeltaSet`. -/
theorem witnessDeltaSet_def (U : Set DcpoP2) (N : ℕ) :
    witnessDeltaSet U N = {δ : Delta | ∃ m ∈ iSet δ, DcpoP2.base (BaseB.topAt m N) ∈ U} := rfl

@[simp, grind =] theorem mem_witnessDeltaSet_iff {U : Set DcpoP2} {N : ℕ} {δ : Delta} :
    δ ∈ witnessDeltaSet U N ↔ ∃ m ∈ iSet δ, DcpoP2.base (BaseB.topAt m N) ∈ U := Iff.rfl

/-- `witnessDeltaSet U N` is the image of `levelWitnessSet U N` under `phi`, hence finite. -/
theorem finite_witnessDeltaSet {U : Set DcpoP2} (hU : IsClosed (WithScott.ofScott ⁻¹' U))
    (htop : DcpoP2.top ∉ U) (N : ℕ) : (witnessDeltaSet U N).Finite := by
  have heq : witnessDeltaSet U N = phi '' levelWitnessSet U N := by
    ext δ
    simp only [mem_witnessDeltaSet_iff, mem_image, mem_levelWitnessSet_iff, E_def]
    constructor
    · intro h
      exact ⟨phi.symm δ, by simpa using h, phi.apply_symm_apply δ⟩
    · rintro ⟨j, hj, rfl⟩
      exact hj
  rw [heq]
  exact (finite_levelWitnessSet hU htop N).image phi

/-- The finite set $S_N = V \cap (\{T(a, N - 1) \mid (a, b) \in K_N\} \cup
\{T(b, N - 1) \mid (a, b) \in K_N\})$ of local tops at level $N - 1$. -/
@[expose] def belowTopsSet (U : Set DcpoP2) (N : ℕ) : Set BaseB :=
  basePart U ∩
    ((fun δ : Delta ↦ BaseB.topAt δ.fst (N - 1)) '' witnessDeltaSet U N ∪
     (fun δ : Delta ↦ BaseB.topAt δ.snd (N - 1)) '' witnessDeltaSet U N)

/-- Unfolding equation for `belowTopsSet`. -/
theorem belowTopsSet_def (U : Set DcpoP2) (N : ℕ) :
    belowTopsSet U N = basePart U ∩
      ((fun δ : Delta ↦ BaseB.topAt δ.fst (N - 1)) '' witnessDeltaSet U N ∪
       (fun δ : Delta ↦ BaseB.topAt δ.snd (N - 1)) '' witnessDeltaSet U N) := rfl

/-- `belowTopsSet U N` is finite. -/
theorem finite_belowTopsSet {U : Set DcpoP2} (hU : IsClosed (WithScott.ofScott ⁻¹' U))
    (htop : DcpoP2.top ∉ U) (N : ℕ) : (belowTopsSet U N).Finite := by
  have hK := finite_witnessDeltaSet hU htop N
  exact ((hK.image _).union (hK.image _)).inter_of_right (basePart U)

/-- The hull $H_N = \mathord{\downarrow}_V T_N \cup \mathord{\downarrow}_V S_N$ inside `BaseB`. -/
@[expose] def hullSetB (U : Set DcpoP2) (N : ℕ) : Set BaseB :=
  {b ∈ basePart U | (∃ y ∈ tailSetB U N, b ≤ y) ∨ (∃ s ∈ belowTopsSet U N, b ≤ s)}

/-- Unfolding equation for `hullSetB`. -/
theorem hullSetB_def (U : Set DcpoP2) (N : ℕ) :
    hullSetB U N =
      {b ∈ basePart U | (∃ y ∈ tailSetB U N, b ≤ y) ∨ (∃ s ∈ belowTopsSet U N, b ≤ s)} := rfl

@[simp, grind =] theorem mem_hullSetB_iff {U : Set DcpoP2} {N : ℕ} {b : BaseB} :
    b ∈ hullSetB U N ↔
      b ∈ basePart U ∧ ((∃ y ∈ tailSetB U N, b ≤ y) ∨ (∃ s ∈ belowTopsSet U N, b ≤ s)) :=
  Iff.rfl

/-- The hull $H_N$ inside the subtype `basePart U`. -/
@[expose] def hullSetV (U : Set DcpoP2) (N : ℕ) : Set (basePart U) :=
  {v : basePart U | v.1 ∈ hullSetB U N}

/-- Unfolding equation for `hullSetV`. -/
theorem hullSetV_def (U : Set DcpoP2) (N : ℕ) :
    hullSetV U N = {v : basePart U | v.1 ∈ hullSetB U N} := rfl

@[simp, grind =] theorem mem_hullSetV_iff {U : Set DcpoP2} {N : ℕ} {v : basePart U} :
    v ∈ hullSetV U N ↔ v.1 ∈ hullSetB U N := Iff.rfl

private lemma isClosed_withScott_downBelowTops {U : Set DcpoP2}
    (hU : IsClosed (WithScott.ofScott ⁻¹' U)) (htop : DcpoP2.top ∉ U) (N : ℕ) :
    IsClosed (WithScott.ofScott ⁻¹' {b : BaseB | ∃ s ∈ belowTopsSet U N, b ≤ s}) := by
  have heq : (WithScott.ofScott ⁻¹' {b : BaseB | ∃ s ∈ belowTopsSet U N, b ≤ s}) =
      ⋃ s ∈ belowTopsSet U N, Iic (WithScott.toScott s) := by
    ext x
    simp only [Iic, mem_preimage, mem_iUnion, exists_prop]
    rfl
  rw [heq]
  exact (finite_belowTopsSet hU htop N).isClosed_biUnion fun _ _ ↦ isClosed_Iic

/-- **Claim 3 (part 1)** (`arxiv:2609.39246`, line 1133): For $N \ge 2$, $H_N$ is Scott-closed in
`BaseB` (and hence in $V$). -/
theorem isClosed_withScott_hullSetB {U : Set DcpoP2} (hU : IsClosed (WithScott.ofScott ⁻¹' U))
    (htop : DcpoP2.top ∉ U) {N : ℕ} (hN : 2 ≤ N) :
    IsClosed (WithScott.ofScott ⁻¹' hullSetB U N) := by
  have hVcl := isClosed_withScott_basePart hU
  have hVlow : IsLowerSet (basePart U) := (isClosed_withScott_iff.mp hVcl).1
  have hVdsc := (isClosed_withScott_iff.mp hVcl).2
  have hScl := isClosed_withScott_downBelowTops hU htop N
  have hSdsc := (isClosed_withScott_iff.mp hScl).2
  rw [isClosed_withScott_iff]
  refine ⟨?_, ?_⟩
  · rintro x z hxz ⟨hzV, ⟨y, hyT, hzy⟩ | ⟨s, hsS, hzs⟩⟩
    · exact ⟨hVlow hxz hzV, Or.inl ⟨y, hyT, hxz.trans hzy⟩⟩
    · exact ⟨hVlow hxz hzV, Or.inr ⟨s, hsS, hxz.trans hzs⟩⟩
  · intro D hDne hDdir dStar hdStar hDsub
    have hdStarV : dStar ∈ basePart U := hVdsc hDne hDdir hdStar fun d hd ↦ (hDsub hd).1
    by_cases hg : ∃ g, IsGreatest D g
    · obtain ⟨g, hgt⟩ := hg
      rw [hdStar.unique hgt.isLUB]
      exact hDsub hgt.1
    · obtain ⟨m, ℓ, δ, hcases, hLUB, _⟩ := directedOn_no_greatest_baseB hDne hDdir hg
      have hdStar_eq : dStar = BaseB.topAt m ℓ := hdStar.unique hLUB
      subst hdStar_eq
      have hDsnd : ∀ d ∈ D, d.snd = ℓ := fun d hd ↦ by
        rcases hcases with ⟨hnat, _⟩ | ⟨hword, _, _⟩
        · obtain ⟨k, rfl⟩ := hnat d hd; rfl
        · obtain ⟨w, rfl⟩ := hword d hd; rfl
      by_cases hℓ_ge : N ≤ ℓ
      · exact ⟨hdStarV, Or.inl ⟨BaseB.topAt m ℓ, ⟨hdStarV, by simpa using hℓ_ge⟩, le_rfl⟩⟩
      · by_cases hℓ_le : ℓ ≤ N - 2
        · have hDsubS : D ⊆ {b : BaseB | ∃ s ∈ belowTopsSet U N, b ≤ s} := by
            intro d hd
            rcases (hDsub hd).2 with ⟨y, hyT, hdy⟩ | hS
            · exfalso
              have hyN : N ≤ y.snd := (mem_tailSetB_iff.mp hyT).2
              have hle1 : y.snd ≤ d.snd + 1 := BaseB.le_snd_add_one_of_le hdy
              rw [hDsnd d hd] at hle1
              omega
            · exact hS
          exact ⟨hdStarV, Or.inr (hSdsc hDne hDdir hdStar hDsubS)⟩
        · have hℓ_eq : ℓ = N - 1 := by omega
          by_cases hexT : ∃ d₀ ∈ D, ∃ y ∈ tailSetB U N, d₀ ≤ y
          · obtain ⟨d₀, hd₀D, y, hyT, hd₀y⟩ := hexT
            have hyV : y ∈ basePart U := (mem_tailSetB_iff.mp hyT).1
            have hyN : N ≤ y.snd := (mem_tailSetB_iff.mp hyT).2
            have hy_le : y.snd ≤ d₀.snd + 1 := BaseB.le_snd_add_one_of_le hd₀y
            have hd₀_snd : d₀.snd = N - 1 := (hDsnd d₀ hd₀D).trans hℓ_eq
            have hysnd : y.snd = N := by omega
            have hyval : y.val = .top :=
              BaseB.val_eq_top_of_le_of_snd_lt hd₀y (by omega : d₀.snd < y.snd)
            have hy_topAt : y = BaseB.topAt y.fst N := BaseB.ext rfl hysnd hyval
            rcases hcases with ⟨hnat, _⟩ | ⟨hword, _, _⟩
            · obtain ⟨p, hd₀_eq⟩ := hnat d₀ hd₀D
              have hd₀_eq' : d₀ = ⟨m, N - 1, .elem δ (.nat p)⟩ := by
                rw [hd₀_eq, hℓ_eq]
              have hle_top := hd₀y
              rw [hy_topAt, hd₀_eq'] at hle_top
              rcases BaseB.le_topAt_iff.mp hle_top with
                ⟨_, hsnd⟩ | ⟨_, _, _, _, hbad, _⟩ | ⟨δ', j, r, _, heq, hyfst, _⟩ |
                ⟨_, _, _, _, _, _, _, hsnd⟩
              · simp only at hsnd; omega
              · simp at hbad
              · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.nat.injEq] at heq
                rcases heq with ⟨rfl, _, rfl, rfl⟩
                have hδK : δ ∈ witnessDeltaSet U N :=
                  ⟨y.fst, ⟨Word.single r, hyfst.symm⟩, hy_topAt ▸ hyV⟩
                refine ⟨hdStarV, Or.inr ⟨BaseB.topAt δ.snd (N - 1), ?_, hℓ_eq ▸ le_rfl⟩⟩
                exact ⟨hℓ_eq ▸ hdStarV, Or.inr ⟨δ, hδK, rfl⟩⟩
              · simp only at hsnd; omega
            · obtain ⟨w, hd₀_eq⟩ := hword d₀ hd₀D
              have hd₀_eq' : d₀ = ⟨m, N - 1, .elem δ (.word w)⟩ := by
                rw [hd₀_eq, hℓ_eq]
              have hle_top := hd₀y
              rw [hy_topAt, hd₀_eq'] at hle_top
              rcases BaseB.le_topAt_iff.mp hle_top with
                ⟨_, hsnd⟩ | ⟨δ', w', x, _, heq, hyfst, _⟩ | ⟨_, _, _, _, hbad, _⟩ |
                ⟨_, _, _, _, _, _, _, hsnd⟩
              · simp only at hsnd; omega
              · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.word.injEq] at heq
                rcases heq with ⟨rfl, _, rfl, rfl⟩
                have hδK : δ ∈ witnessDeltaSet U N := ⟨y.fst, ⟨x, hyfst.symm⟩, hy_topAt ▸ hyV⟩
                refine ⟨hdStarV, Or.inr ⟨BaseB.topAt δ.fst (N - 1), ?_, hℓ_eq ▸ le_rfl⟩⟩
                exact ⟨hℓ_eq ▸ hdStarV, Or.inl ⟨δ, hδK, rfl⟩⟩
              · simp only [BaseB.mk.injEq, BaseL.elem.injEq, reduceCtorEq, and_false] at hbad
              · simp only at hsnd; omega
          · push Not at hexT
            have hDsubS : D ⊆ {b : BaseB | ∃ s ∈ belowTopsSet U N, b ≤ s} := by
              intro d hd
              rcases (hDsub hd).2 with ⟨y, hyT, hdy⟩ | hS
              · exact absurd hdy (hexT d hd y hyT)
              · exact hS
            exact ⟨hdStarV, Or.inr (hSdsc hDne hDdir hdStar hDsubS)⟩

/-- **Claim 3 (part 2)** (`arxiv:2609.39246`, line 1133): For $N \ge 2$, $H_N$ is Scott-closed in
$V = \mathrm{basePart}\ U$. -/
theorem isClosed_withScott_hullSetV {U : Set DcpoP2} (hU : IsClosed (WithScott.ofScott ⁻¹' U))
    (htop : DcpoP2.top ∉ U) {N : ℕ} (hN : 2 ≤ N) :
    IsClosed (WithScott.ofScott ⁻¹' hullSetV U N) := by
  rw [isClosed_scott_subtype_iff_of_isClosed (isClosed_withScott_basePart hU)]
  have heq : (Subtype.val : basePart U → BaseB) '' hullSetV U N = hullSetB U N := by
    ext b
    exact ⟨fun ⟨v, hv, hvb⟩ ↦ hvb ▸ hv, fun hb ↦ ⟨⟨b, hb.1⟩, hb, rfl⟩⟩
  rw [heq]
  exact isClosed_withScott_hullSetB hU htop hN

/-- **Claim 3 (part 3)** (`arxiv:2609.39246`, line 1133): For $N \ge 2$, the Scott closure of
$T_N$ in $V$ is contained in $H_N$. -/
theorem closure_tailSetV_subset_hullSetV {U : Set DcpoP2}
    (hU : IsClosed (WithScott.ofScott ⁻¹' U)) (htop : DcpoP2.top ∉ U) {N : ℕ} (hN : 2 ≤ N) :
    closure (WithScott.toScott '' tailSetV U N) ⊆ WithScott.toScott '' hullSetV U N := by
  have heq : WithScott.toScott '' hullSetV U N = WithScott.ofScott ⁻¹' hullSetV U N := by
    ext x
    exact ⟨fun ⟨v, hv, hvx⟩ ↦ hvx ▸ hv, fun hx ↦ ⟨WithScott.ofScott x, hx, rfl⟩⟩
  rw [heq]
  refine closure_minimal ?_ (isClosed_withScott_hullSetV hU htop hN)
  rintro _ ⟨v, hvT, rfl⟩
  exact ⟨v.2, Or.inl ⟨v.1, mem_tailSetB_iff.mpr ⟨v.2, mem_tailSetV_iff.mp hvT⟩, le_rfl⟩⟩

/-- **Claim 3 (part 4)** (`arxiv:2609.39246`, line 1133):
$H_N \subseteq V \cap \bigcup_{k \ge N - 2} L_k$. -/
theorem hullSetB_subset_biUnion_levelSetB (U : Set DcpoP2) (N : ℕ) :
    hullSetB U N ⊆ basePart U ∩ ⋃ (k : ℕ) (_ : N - 2 ≤ k), levelSetB k := by
  rintro x ⟨hxV, ⟨y, hyT, hxy⟩ | ⟨s, hsS, hxs⟩⟩
  · refine ⟨hxV, mem_iUnion₂.mpr ⟨x.snd, ?_, rfl⟩⟩
    have hyN : N ≤ y.snd := (mem_tailSetB_iff.mp hyT).2
    have hle : y.snd ≤ x.snd + 1 := BaseB.le_snd_add_one_of_le hxy
    omega
  · refine ⟨hxV, mem_iUnion₂.mpr ⟨x.snd, ?_, rfl⟩⟩
    have hs_snd : s.snd = N - 1 := by
      rcases hsS.2 with ⟨δ, _, rfl⟩ | ⟨δ, _, rfl⟩ <;> rfl
    have hle : s.snd ≤ x.snd + 1 := BaseB.le_snd_add_one_of_le hxs
    omega

/-! ### 5. Scott-Open Exhaustion $Z_N = V \setminus \overline{(T_N)}_{\Sigma V}$ (Claim 4) -/

/-- The Scott-open complement $Z_N = V \setminus \overline{(T_N)}_{\Sigma V}$ in `basePart U`. -/
@[expose] def openSliceB (U : Set DcpoP2) (N : ℕ) : Set (basePart U) :=
  (WithScott.toScott ⁻¹' closure (WithScott.toScott '' tailSetV U N))ᶜ

/-- Unfolding equation for `openSliceB`. -/
theorem openSliceB_def (U : Set DcpoP2) (N : ℕ) :
    openSliceB U N = (WithScott.toScott ⁻¹' closure (WithScott.toScott '' tailSetV U N))ᶜ := rfl

/-- The Scott-open set $Z_N$ viewed inside the subtype `U : Set DcpoP2`. -/
@[expose] noncomputable def openSliceU (U : Set DcpoP2) (N : ℕ) : Set U :=
  (Subtype.val : baseSubU U → U) '' (basePartOrderIsoBaseSubU U '' openSliceB U N)

/-- Unfolding equation for `openSliceU`. -/
theorem openSliceU_def (U : Set DcpoP2) (N : ℕ) :
    openSliceU U N =
      (Subtype.val : baseSubU U → U) '' (basePartOrderIsoBaseSubU U '' openSliceB U N) := rfl

@[simp, grind =] theorem mem_openSliceU_iff {U : Set DcpoP2} {N : ℕ} {u : U} :
    u ∈ openSliceU U N ↔ ∃ b : basePart U, b ∈ openSliceB U N ∧ DcpoP2.base b.1 = u.1 := by
  simp only [openSliceU_def, mem_image]
  constructor
  · rintro ⟨w, ⟨b, hbZ, rfl⟩, hwu⟩
    exact ⟨b, hbZ, by simpa using congrArg (fun x : U ↦ x.1) hwu⟩
  · rintro ⟨b, hbZ, hbu⟩
    exact ⟨basePartOrderIsoBaseSubU U b, ⟨b, hbZ, rfl⟩, Subtype.ext (by simpa using hbu)⟩

/-- **Claim 4 (part 1)** (`arxiv:2609.39246`, line 1240): $Z_N$ is Scott-open in $V$. -/
theorem isOpen_scott_openSliceB (U : Set DcpoP2) (N : ℕ) :
    IsOpen[scott (basePart U) univ] (openSliceB U N) := by
  let _ : TopologicalSpace (basePart U) := scott (basePart U) univ
  change IsOpen (WithScott.toScott ⁻¹' closure (WithScott.toScott '' tailSetV U N))ᶜ
  exact (isClosed_closure.preimage continuous_id).isOpen_compl

/-- **Claim 4 (part 2)** (`arxiv:2609.39246`, line 1240): If $U$ is Scott-closed in $P_2$ and
$\top_2 \notin U$, then $Z_N$ is Scott-open in $U$. -/
theorem isOpen_scott_openSliceU {U : Set DcpoP2} (hU : IsClosed (WithScott.ofScott ⁻¹' U))
    (htop : DcpoP2.top ∉ U) (N : ℕ) : IsOpen[scott U univ] (openSliceU U N) := by
  have _ : Order.IsDirectedComplete U := isDirectedComplete_subtype_of_isClosed_scott hU
  rw [openSliceU_def]
  rw [← isOpen_scott_subtype_iff_of_isOpen (isOpen_scott_baseSubU hU htop)]
  have hopenB := isOpen_scott_iff.mp (isOpen_scott_openSliceB U N)
  let e := basePartOrderIsoBaseSubU U
  rw [isOpen_scott_iff]
  refine ⟨?_, ?_⟩
  · rintro _ w₂ hle ⟨b₁, hb₁, rfl⟩
    refine ⟨e.symm w₂, hopenB.1 (e.le_symm_apply.mpr hle) hb₁, e.apply_symm_apply w₂⟩
  · intro D hDne hDdir u hu ⟨b, hbZ, hbu⟩
    subst hbu
    let D' : Set (basePart U) := e.symm '' D
    have hD'ne : D'.Nonempty := hDne.image e.symm
    have hD'dir : DirectedOn (· ≤ ·) D' := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hxz, hyz⟩ := hDdir x hx y hy
      exact ⟨e.symm z, ⟨z, hz, rfl⟩, e.symm.monotone hxz, e.symm.monotone hyz⟩
    have hD'lub : IsLUB D' b := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨d, hd, rfl⟩
        exact e.symm_apply_le.mpr (hu.1 hd)
      · intro c hc
        exact e.map_rel_iff.mp (hu.2 fun d hd ↦ e.symm_apply_le.mp (hc ⟨d, hd, rfl⟩))
    obtain ⟨_, ⟨d, hdD, rfl⟩, hdZ⟩ := hopenB.2 hD'ne hD'dir hD'lub hbZ
    exact ⟨d, hdD, ⟨e.symm d, hdZ, e.apply_symm_apply d⟩⟩

/-- Monotonicity $Z_N \subseteq Z_M$ for $N \le M$. -/
theorem openSliceB_mono {U : Set DcpoP2} {N M : ℕ} (hNM : N ≤ M) :
    openSliceB U N ⊆ openSliceB U M := by
  intro v hv hcl
  apply hv
  have hsub : tailSetV U M ⊆ tailSetV U N := fun w hw ↦
    mem_tailSetV_iff.mpr (le_trans hNM (mem_tailSetV_iff.mp hw))
  exact closure_mono (image_mono (f := WithScott.toScott) hsub) hcl

/-- Monotonicity $Z_N \subseteq Z_M$ inside `U` for $N \le M$. -/
theorem openSliceU_mono {U : Set DcpoP2} {N M : ℕ} (hNM : N ≤ M) :
    openSliceU U N ⊆ openSliceU U M :=
  image_mono (image_mono (openSliceB_mono hNM))

/-- **Claim 4 (part 3)** (`arxiv:2609.39246`, line 1240): $\bigcup_{N \ge 2} Z_N = V$. -/
theorem biUnion_openSliceB_eq_univ {U : Set DcpoP2} (hU : IsClosed (WithScott.ofScott ⁻¹' U))
    (htop : DcpoP2.top ∉ U) : (⋃ (N : ℕ) (_ : 2 ≤ N), openSliceB U N) = univ := by
  ext v
  simp only [mem_iUnion, exists_prop, mem_univ, iff_true]
  refine ⟨v.1.snd + 3, by omega, fun hcl ↦ ?_⟩
  obtain ⟨w, hwH, hwv⟩ := closure_tailSetV_subset_hullSetV hU htop (by omega : 2 ≤ v.1.snd + 3) hcl
  have hw_eq : w = v := WithScott.toScott.injective hwv
  subst hw_eq
  have hlevel := hullSetB_subset_biUnion_levelSetB U (w.1.snd + 3) hwH
  obtain ⟨k, hk, hvk⟩ := mem_iUnion₂.mp hlevel.2
  have hw_snd : w.1.snd = k := hvk
  omega

/-- **Claim 4 (part 4)** (`arxiv:2609.39246`, line 1240): $\bigcup_{N \ge 2} Z_N = V$ inside `U`. -/
theorem biUnion_openSliceU_eq_baseSubU {U : Set DcpoP2} (hU : IsClosed (WithScott.ofScott ⁻¹' U))
    (htop : DcpoP2.top ∉ U) : (⋃ (N : ℕ) (_ : 2 ≤ N), openSliceU U N) = baseSubU U := by
  ext u
  simp only [mem_iUnion, exists_prop, mem_openSliceU_iff, mem_baseSubU_iff]
  constructor
  · rintro ⟨_, _, b, _, hbu⟩
    exact ⟨b.1, hbu.symm⟩
  · rintro ⟨b, hbu⟩
    have hbu' : DcpoP2.base b = u.1 := hbu.symm
    have hbU : DcpoP2.base b ∈ U := hbu' ▸ u.2
    have hb : (⟨b, hbU⟩ : basePart U) ∈ ⋃ (N : ℕ) (_ : 2 ≤ N), openSliceB U N := by
      rw [biUnion_openSliceB_eq_univ hU htop]
      trivial
    obtain ⟨N, hN, hbZ⟩ := mem_iUnion₂.mp hb
    exact ⟨N, hN, ⟨b, hbU⟩, hbZ, hbu'⟩

/-! ### 6. Claim 5 & Sobriety of $\Sigma \Gamma P_2$ (Claims 6–8) -/

/-- The truncated slice $C_N = V \cap B_{\le N - 1}$ inside `BaseB`. -/
@[expose] def truncBasePart (U : Set DcpoP2) (N : ℕ) : Set BaseB :=
  basePart U ∩ leLevelSetB (N - 1)

/-- Unfolding equation for `truncBasePart`. -/
theorem truncBasePart_def (U : Set DcpoP2) (N : ℕ) :
    truncBasePart U N = basePart U ∩ leLevelSetB (N - 1) := rfl

@[simp, grind =] theorem mem_truncBasePart_iff {U : Set DcpoP2} {N : ℕ} {b : BaseB} :
    b ∈ truncBasePart U N ↔ b ∈ basePart U ∧ b.snd ≤ N - 1 := Iff.rfl

/-- $C_N = V \cap B_{\le N - 1}$ is Scott-closed in `BaseB`. -/
theorem isClosed_withScott_truncBasePart {U : Set DcpoP2}
    (hU : IsClosed (WithScott.ofScott ⁻¹' U)) (N : ℕ) :
    IsClosed (WithScott.ofScott ⁻¹' truncBasePart U N) :=
  (isClosed_withScott_basePart hU).inter (isClosed_withScott_leLevelSetB (N - 1))

private def gammaOrderIsoOfOrderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    Gamma P ≃o Gamma Q where
  toFun G :=
    ⟨withScottHomeomorphOfOrderIso e '' (G : Set (WithScott P)),
      (withScottHomeomorphOfOrderIso e).isClosedEmbedding.isClosed_iff_image_isClosed.mp G.isClosed⟩
  invFun H :=
    ⟨(withScottHomeomorphOfOrderIso e).symm '' (H : Set (WithScott Q)),
      (withScottHomeomorphOfOrderIso e).symm.isClosedEmbedding.isClosed_iff_image_isClosed.mp
        H.isClosed⟩
  left_inv G := by
    ext x
    simp
  right_inv H := by
    ext x
    simp
  map_rel_iff' {G₁ G₂} := by
    change (withScottHomeomorphOfOrderIso e '' (G₁ : Set (WithScott P))) ⊆
        (withScottHomeomorphOfOrderIso e '' (G₂ : Set (WithScott P))) ↔
      (G₁ : Set (WithScott P)) ⊆ (G₂ : Set (WithScott P))
    exact Set.image_subset_image_iff (withScottHomeomorphOfOrderIso e).injective

/-- **Claim 5** (`arxiv:2609.39246`, line 1250): Under the level-bounded sobriety hypothesis on
$B$, $\Sigma \Gamma Z_N$ is sober for every $N \ge 2$. -/
theorem quasiSober_gamma_openSliceU {U : Set DcpoP2}
    (hU : IsClosed (WithScott.ofScott ⁻¹' U))
    (hlevel : ∀ W : Set BaseB, (∃ n : ℕ, W ⊆ leLevelSetB n) →
      IsClosed (WithScott.ofScott ⁻¹' W) → QuasiSober (WithScott (Gamma W)))
    {N : ℕ} (hN : 2 ≤ N) :
    QuasiSober (WithScott (Gamma (openSliceU U N))) := by
  classical
  have hCNcl : IsClosed (WithScott.ofScott ⁻¹' truncBasePart U N) :=
    isClosed_withScott_truncBasePart hU N
  have _ : Order.IsDirectedComplete (truncBasePart U N) :=
    isDirectedComplete_subtype_of_isClosed_scott hCNcl
  have hCNsob : QuasiSober (WithScott (Gamma (truncBasePart U N))) :=
    hlevel (truncBasePart U N) ⟨N - 1, inter_subset_right⟩ hCNcl
  have hVcl := isClosed_withScott_basePart hU
  have _ : Order.IsDirectedComplete (basePart U) :=
    isDirectedComplete_subtype_of_isClosed_scott hVcl
  let Z_CN : Set (truncBasePart U N) :=
    {w : truncBasePart U N | (⟨w.1, w.2.1⟩ : basePart U) ∈ openSliceB U N}
  have hZ_CN_open : IsOpen[scott (truncBasePart U N) univ] Z_CN := by
    have hZopenB := isOpen_scott_iff.mp (isOpen_scott_openSliceB U N)
    rw [isOpen_scott_iff]
    refine ⟨fun w₁ w₂ h₁₂ hw₁ ↦ hZopenB.1 h₁₂ hw₁, ?_⟩
    intro D hDne hDdir w hw hwZ
    let liftD : Set (basePart U) :=
      (fun x : truncBasePart U N ↦ (⟨x.1, x.2.1⟩ : basePart U)) '' D
    have hlift_ne : liftD.Nonempty := hDne.image _
    have hlift_dir : DirectedOn (· ≤ ·) liftD := directedOn_image.mpr hDdir
    obtain ⟨u, hu⟩ := Order.IsDirectedComplete.exists_isLUB hlift_ne hlift_dir
    have hu_le_w : u ≤ ⟨w.1, w.2.1⟩ := hu.2 (by rintro _ ⟨x, hx, rfl⟩; exact hw.1 hx)
    have hu_snd : u.1.snd ≤ N - 1 := (BaseB.snd_le_of_le hu_le_w).trans w.2.2
    have hw_le_u : w ≤ ⟨u.1, ⟨u.2, hu_snd⟩⟩ := hw.2 fun x hx ↦ hu.1 ⟨x, hx, rfl⟩
    have hu_eq : u = ⟨w.1, w.2.1⟩ := le_antisymm hu_le_w hw_le_u
    have hu_lub : IsLUB liftD ⟨w.1, w.2.1⟩ := hu_eq ▸ hu
    obtain ⟨_, ⟨x, hxD, rfl⟩, hxZ⟩ := hZopenB.2 hlift_ne hlift_dir hu_lub hwZ
    exact ⟨x, hxD, hxZ⟩
  have hInterSob :
      QuasiSober (WithScott (Gamma (univ ∩ Z_CN : Set (truncBasePart U N)))) :=
    quasiSober_gamma_inter isClosed_univ hZ_CN_open hCNsob
  have hZN_sub_CN : ∀ v ∈ openSliceB U N, v.1.snd ≤ N - 1 := by
    intro v hv
    have hvnotT : v ∉ tailSetV U N := fun hvT ↦
      hv (subset_closure (s := WithScott.toScott '' tailSetV U N) ⟨v, hvT, rfl⟩)
    have hnot_ge : ¬ N ≤ v.1.snd := fun hge ↦ hvnotT (mem_tailSetV_iff.mpr hge)
    omega
  let e : openSliceU U N ≃o (univ ∩ Z_CN : Set (truncBasePart U N)) :=
    { toFun := fun u ↦
        have hex : ∃ b : basePart U, b ∈ openSliceB U N ∧ DcpoP2.base b.1 = u.1.1 :=
          (mem_openSliceU_iff).mp u.2
        ⟨⟨hex.choose.1, ⟨hex.choose.2, hZN_sub_CN hex.choose hex.choose_spec.1⟩⟩,
          trivial, hex.choose_spec.1⟩
      invFun := fun z ↦
        ⟨⟨DcpoP2.base z.1.1, z.1.2.1⟩,
          (mem_openSliceU_iff).mpr ⟨⟨z.1.1, z.1.2.1⟩, z.2.2, rfl⟩⟩
      left_inv := fun u ↦ by
        ext
        exact ((mem_openSliceU_iff).mp u.2).choose_spec.2
      right_inv := fun z ↦ by
        apply Subtype.ext
        apply Subtype.ext
        have hex : ∃ b : basePart U, b ∈ openSliceB U N ∧ DcpoP2.base b.1 = DcpoP2.base z.1.1 :=
          ⟨⟨z.1.1, z.1.2.1⟩, z.2.2, rfl⟩
        exact DcpoP2.base.inj hex.choose_spec.2
      map_rel_iff' := by
        intro u₁ u₂
        have h₁ := ((mem_openSliceU_iff).mp u₁.2).choose_spec.2
        have h₂ := ((mem_openSliceU_iff).mp u₂.2).choose_spec.2
        change ((mem_openSliceU_iff).mp u₁.2).choose.1 ≤
            ((mem_openSliceU_iff).mp u₂.2).choose.1 ↔ u₁.1.1 ≤ u₂.1.1
        rw [← DcpoP2.base_le_base_iff, h₁, h₂] }
  exact (quasiSober_withScott_iff_of_orderIso (gammaOrderIsoOfOrderIso e)).mpr hInterSob

section Claims6to8

private lemma isLUB_withScott_image_iff' {P : Type*} [Preorder P] {D : Set P} {u : P} :
    IsLUB (WithScott.toScott '' D) (WithScott.toScott u) ↔ IsLUB D u :=
  ⟨fun h ↦ ⟨fun d hd ↦ h.1 ⟨d, hd, rfl⟩, fun b hb ↦ h.2 (by rintro _ ⟨d, hd, rfl⟩; exact hb hd)⟩,
   fun h ↦ ⟨by rintro _ ⟨d, hd, rfl⟩; exact h.1 hd, fun b hb ↦ h.2 fun d hd ↦ hb ⟨d, hd, rfl⟩⟩⟩

private lemma isLUB_withScott_ofScott_sSup' {L : Type*} [CompleteLattice L]
    (𝒟 : Set (WithScott L)) :
    IsLUB 𝒟 (WithScott.toScott (sSup (WithScott.ofScott '' 𝒟))) :=
  ⟨fun D hD ↦ le_sSup (α := L) ⟨D, hD, rfl⟩,
   fun B hB ↦ sSup_le (α := L) (by rintro _ ⟨D, hD, rfl⟩; exact hB hD)⟩

private def restrictGammaU {U : Type*} [PartialOrder U] [Order.IsDirectedComplete U]
    {V : Set U} (hV : IsOpen[scott U univ] V) (F : Gamma U) : Gamma V :=
  ⟨WithScott.ofScott ⁻¹'
      ((Subtype.val : V → U) ⁻¹' (WithScott.toScott ⁻¹' (F : Set (WithScott U)))),
    (scottClosed_subtype_iff_exists_inter hV _).mpr ⟨F, rfl⟩⟩

private def extendGammaU {U : Type*} [PartialOrder U] {V : Set U} (G : Gamma V) : Gamma U :=
  Closeds.closure (WithScott.ofScott ⁻¹'
    ((Subtype.val : V → U) '' (WithScott.toScott ⁻¹' (G : Set (WithScott V)))))

private lemma restrictGammaU_extendGammaU {U : Type*} [PartialOrder U]
    [Order.IsDirectedComplete U] {V : Set U} (hV : IsOpen[scott U univ] V) (G : Gamma V) :
    restrictGammaU hV (extendGammaU G) = G := by
  ext v
  change v ∈ restrictGammaU hV (extendGammaU G) ↔ v ∈ G
  simp only [restrictGammaU, extendGammaU, Closeds.mem_mk, Closeds.closure, mem_preimage]
  constructor
  · intro hvcl
    by_contra hvG
    let _ : TopologicalSpace V := scott V univ
    have hVopen : IsOpen (WithScott.toScott ⁻¹' (G : Set (WithScott V)))ᶜ :=
      (G.isClosed : IsClosed (WithScott.ofScott ⁻¹'
        (WithScott.toScott ⁻¹' (G : Set (WithScott V))))).isOpen_compl
    have hUopen : IsOpen (WithScott.ofScott ⁻¹'
        ((Subtype.val : V → U) '' (WithScott.toScott ⁻¹' (G : Set (WithScott V)))ᶜ)) :=
      (isOpen_scott_subtype_iff_of_isOpen hV _).mp hVopen
    have hmem : WithScott.toScott (WithScott.ofScott v).1 ∈ WithScott.ofScott ⁻¹'
        ((Subtype.val : V → U) '' (WithScott.toScott ⁻¹' (G : Set (WithScott V)))ᶜ) :=
      ⟨WithScott.ofScott v, hvG, rfl⟩
    obtain ⟨_, hU_hit, ⟨w, hwG, rfl⟩⟩ := mem_closure_iff.mp hvcl _ hUopen hmem
    rcases hU_hit with ⟨w', hw'notG, hw'eq⟩
    exact hw'notG ((Subtype.ext hw'eq : w' = w) ▸ hwG)
  · intro hvG
    exact subset_closure ⟨WithScott.ofScott v, hvG, rfl⟩

private lemma extendGammaU_restrictGammaU_le {U : Type*} [PartialOrder U]
    [Order.IsDirectedComplete U] {V : Set U} (hV : IsOpen[scott U univ] V) (F : Gamma U) :
    extendGammaU (restrictGammaU hV F) ≤ F := by
  rw [extendGammaU, Closeds.closure_le]
  rintro _ ⟨v, hvF, rfl⟩
  exact hvF

private lemma continuous_toScott_gamma_of_sSup {A B : Type*} [CompleteLattice A]
    [CompleteLattice B] (g : A → B)
    (hg : ∀ 𝒟 : Set (WithScott A), 𝒟.Nonempty → DirectedOn (· ≤ ·) 𝒟 →
      IsLUB ((fun x : WithScott A ↦ WithScott.toScott (g (WithScott.ofScott x))) '' 𝒟)
        (WithScott.toScott (g (sSup (WithScott.ofScott '' 𝒟))))) :
    Continuous (fun x : WithScott A ↦ WithScott.toScott (g (WithScott.ofScott x))) := by
  rw [← IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ ↦ trivial),
    scottContinuousOn_univ]
  intro 𝒟 h𝒟ne h𝒟dir S hSlub
  have hS : S = WithScott.toScott (sSup (WithScott.ofScott '' 𝒟)) :=
    hSlub.unique (isLUB_withScott_ofScott_sSup' 𝒟)
  subst hS
  exact hg 𝒟 h𝒟ne h𝒟dir

private lemma restrictGammaU_continuous {U : Type*} [PartialOrder U]
    [Order.IsDirectedComplete U] {V : Set U} (hV : IsOpen[scott U univ] V) :
    Continuous (fun F : WithScott (Gamma U) ↦
      WithScott.toScott (restrictGammaU hV (WithScott.ofScott F))) := by
  refine continuous_toScott_gamma_of_sSup (restrictGammaU hV) fun 𝒞 _ _ ↦ ?_
  refine ⟨?_, fun B hB ↦ ?_⟩
  · rintro _ ⟨C, hC, rfl⟩
    intro v hv
    exact le_sSup (mem_image_of_mem WithScott.ofScott hC) hv
  · intro v hv
    change WithScott.toScott (WithScott.ofScott v).1 ∈
      ((sSup (WithScott.ofScott '' 𝒞) : Gamma U) : Set (WithScott U)) at hv
    rw [Closeds.coe_sSup] at hv
    by_contra hvnotB
    let _ : TopologicalSpace V := scott V univ
    have hVopen : IsOpen (WithScott.toScott ⁻¹'
        ((WithScott.ofScott B : Gamma V) : Set (WithScott V)))ᶜ :=
      ((WithScott.ofScott B : Gamma V).isClosed : IsClosed (WithScott.ofScott ⁻¹'
        (WithScott.toScott ⁻¹' ((WithScott.ofScott B : Gamma V) : Set (WithScott V))))).isOpen_compl
    have hUopen : IsOpen (WithScott.ofScott ⁻¹'
        ((Subtype.val : V → U) '' (WithScott.toScott ⁻¹'
          ((WithScott.ofScott B : Gamma V) : Set (WithScott V)))ᶜ)) :=
      (isOpen_scott_subtype_iff_of_isOpen hV _).mp hVopen
    have hmem : WithScott.toScott (WithScott.ofScott v).1 ∈ WithScott.ofScott ⁻¹'
        ((Subtype.val : V → U) '' (WithScott.toScott ⁻¹'
          ((WithScott.ofScott B : Gamma V) : Set (WithScott V)))ᶜ) :=
      ⟨WithScott.ofScott v, hvnotB, rfl⟩
    obtain ⟨_, ⟨w, hwnotB, hw⟩, _, ⟨_, ⟨C, hC𝒞, rfl⟩, rfl⟩, hxC⟩ :=
      mem_closure_iff.mp hv _ hUopen hmem
    have hle : restrictGammaU hV (WithScott.ofScott C) ≤ WithScott.ofScott B :=
      hB (mem_image_of_mem _ hC𝒞)
    have hweq : w.1 = _ := hw
    have hwc : WithScott.toScott w.1 ∈ ((WithScott.ofScott C : Gamma U) : Set (WithScott U)) := by
      rw [hweq]; exact hxC
    exact hwnotB (hle hwc)

private lemma extendGammaU_continuous {U : Type*} [PartialOrder U]
    [Order.IsDirectedComplete U] {V : Set U} (hV : IsOpen[scott U univ] V) :
    Continuous (fun G : WithScott (Gamma V) ↦
      WithScott.toScott (extendGammaU (WithScott.ofScott G))) := by
  refine continuous_toScott_gamma_of_sSup extendGammaU fun 𝒟 _ _ ↦ ?_
  refine ⟨?_, fun B hB ↦ ?_⟩
  · rintro _ ⟨D, hD, rfl⟩
    change extendGammaU (WithScott.ofScott D) ≤ extendGammaU (sSup (WithScott.ofScott '' 𝒟))
    exact Closeds.closure_le.mpr (subset_closure.trans'
      (preimage_mono (image_mono (le_sSup (mem_image_of_mem WithScott.ofScott hD)))))
  · change extendGammaU (sSup (WithScott.ofScott '' 𝒟)) ≤ WithScott.ofScott B
    rw [extendGammaU, Closeds.closure_le]
    rintro _ ⟨v, hv, rfl⟩
    change WithScott.toScott v ∈ ((sSup (WithScott.ofScott '' 𝒟) : Gamma V) : Set (WithScott V))
      at hv
    rw [Closeds.coe_sSup] at hv
    by_contra hvnotB
    let _ : TopologicalSpace U := scott U univ
    have hUopen : IsOpen (WithScott.toScott ⁻¹'
        ((WithScott.ofScott B : Gamma U) : Set (WithScott U)))ᶜ :=
      ((WithScott.ofScott B : Gamma U).isClosed : IsClosed (WithScott.ofScott ⁻¹'
        (WithScott.toScott ⁻¹' ((WithScott.ofScott B : Gamma U) : Set (WithScott U))))).isOpen_compl
    have hVopen : IsOpen (WithScott.ofScott ⁻¹' ((Subtype.val : V → U) ⁻¹'
        (WithScott.toScott ⁻¹' ((WithScott.ofScott B : Gamma U) : Set (WithScott U)))ᶜ)) := by
      change IsOpen[scott V univ] ((Subtype.val : V → U) ⁻¹'
        (WithScott.toScott ⁻¹' ((WithScott.ofScott B : Gamma U) : Set (WithScott U)))ᶜ)
      rw [isOpen_scott_subtype_iff_of_isOpen hV]
      have heq : (Subtype.val : V → U) '' ((Subtype.val : V → U) ⁻¹'
          (WithScott.toScott ⁻¹' ((WithScott.ofScott B : Gamma U) : Set (WithScott U)))ᶜ) =
          V ∩ (WithScott.toScott ⁻¹'
            ((WithScott.ofScott B : Gamma U) : Set (WithScott U)))ᶜ := by
        ext x
        exact ⟨fun ⟨⟨y, hyV⟩, hyB, hyx⟩ ↦ ⟨hyx ▸ hyV, hyx ▸ hyB⟩,
          fun ⟨hxV, hxB⟩ ↦ ⟨⟨x, hxV⟩, show (⟨x, hxV⟩ : V) ∈ _ from hxB, rfl⟩⟩
      rw [heq]
      exact @IsOpen.inter U (scott U univ) _ _ hV hUopen
    obtain ⟨w', hw'notB, _, ⟨_, ⟨D, hD𝒟, rfl⟩, rfl⟩, hwD⟩ :=
      mem_closure_iff.mp hv _ hVopen hvnotB
    exact hw'notB
      (hB (mem_image_of_mem _ hD𝒟) (subset_closure ⟨WithScott.ofScott w', hwD, rfl⟩))

private lemma addPrincipal_continuous {U : Type*} [PartialOrder U] (t : WithScott U) :
    Continuous (fun L : WithScott (Gamma U) ↦
      WithScott.toScott (WithScott.ofScott L ⊔ Closeds.closure {t})) := by
  refine continuous_toScott_gamma_of_sSup
    (fun L : Gamma U ↦ L ⊔ Closeds.closure {t}) fun 𝒟 h𝒟ne _ ↦ ?_
  let f : WithScott (Gamma U) → WithScott (Gamma U) :=
    fun L ↦ WithScott.toScott (WithScott.ofScott L ⊔ Closeds.closure {t})
  refine ⟨?_, fun B hB ↦ ?_⟩
  · rintro _ ⟨L, hL, rfl⟩
    change WithScott.ofScott L ⊔ Closeds.closure {t} ≤
      sSup (WithScott.ofScott '' 𝒟) ⊔ Closeds.closure {t}
    exact sup_le_sup_right (le_sSup (mem_image_of_mem WithScott.ofScott hL)) _
  · change sSup (WithScott.ofScott '' 𝒟) ⊔ Closeds.closure {t} ≤ WithScott.ofScott B
    have hsup : Closeds.closure {t} ≤ WithScott.ofScott B := by
      obtain ⟨L₀, hL₀⟩ := h𝒟ne
      exact le_sup_right.trans (hB (mem_image_of_mem f hL₀))
    refine sup_le (sSup_le ?_) hsup
    rintro _ ⟨L, hL𝒟, rfl⟩
    exact le_sup_left.trans (hB (mem_image_of_mem f hL𝒟))

private lemma isClosed_sUnion_closeds {P : Type*} [PartialOrder P]
    {𝒜 : Set (WithScott (Gamma P))} (h𝒜cl : IsClosed 𝒜) :
    IsClosed (⋃ F ∈ 𝒜, ((WithScott.ofScott F : Gamma P) : Set (WithScott P))) := by
  let xi : WithScott P → WithScott (Gamma P) := fun u ↦ WithScott.toScott (Closeds.closure {u})
  have hxicont : Continuous xi := by
    rw [← IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ ↦ trivial),
      scottContinuousOn_univ]
    intro D hDne hDdir u hu
    refine ⟨?_, fun B hB ↦ ?_⟩
    · rintro _ ⟨d, hd, rfl⟩
      change Closeds.closure ({d} : Set (WithScott P)) ≤ Closeds.closure {u}
      refine Closeds.closure_le.mpr (singleton_subset_iff.mpr ?_)
      change d ∈ closure ({u} : Set (WithScott P))
      rw [IsScott.closure_singleton]
      exact hu.1 hd
    · change Closeds.closure ({u} : Set (WithScott P)) ≤ WithScott.ofScott B
      rw [Closeds.closure_le, singleton_subset_iff]
      have hBdir := (isClosed_withScott_iff.mp (WithScott.ofScott B).isClosed).2
      have hsub : WithScott.ofScott '' D ⊆
          WithScott.toScott ⁻¹' ((WithScott.ofScott B : Gamma P) : Set (WithScott P)) := by
        rintro _ ⟨d, hd, rfl⟩
        have hdB : Closeds.closure ({d} : Set (WithScott P)) ≤ WithScott.ofScott B :=
          hB (mem_image_of_mem xi hd)
        exact hdB (subset_closure (mem_singleton _))
      exact hBdir (hDne.image WithScott.ofScott) (directedOn_image.mpr hDdir)
        (isLUB_withScott_image_iff'.mpr hu) hsub
  have heq : (⋃ F ∈ 𝒜, ((WithScott.ofScott F : Gamma P) : Set (WithScott P))) = xi ⁻¹' 𝒜 := by
    ext u
    simp only [mem_iUnion, exists_prop, mem_preimage, xi]
    constructor
    · rintro ⟨F, hF𝒜, huF⟩
      have hle : Closeds.closure {u} ≤ WithScott.ofScott F :=
        Closeds.closure_le.mpr (singleton_subset_iff.mpr huF)
      exact (IsScott.isLowerSet_of_isClosed h𝒜cl) hle hF𝒜
    · intro hu𝒜
      exact ⟨Closeds.closure {u}, hu𝒜, subset_closure (mem_singleton u)⟩
  rw [heq]
  exact h𝒜cl.preimage hxicont

private lemma isOpen_mem_gamma_of_isCompactElement {U : Type*} [PartialOrder U]
    {x : U} (hx : IsCompactElement x) :
    IsOpen {F : WithScott (Gamma U) |
      WithScott.toScott x ∈ ((WithScott.ofScott F : Gamma U) : Set (WithScott U))} := by
  let Sx : Set (Gamma U) := {F : Gamma U | WithScott.toScott x ∈ (F : Set (WithScott U))}
  have hSx : IsOpen[scott (Gamma U) univ] Sx := by
    rw [isOpen_scott_iff]
    refine ⟨fun F G hFG hxF ↦ hFG hxF, ?_⟩
    intro 𝒟 h𝒟ne h𝒟dir S hSlub hxS
    have hS : S = sSup 𝒟 := hSlub.unique (isLUB_sSup 𝒟)
    subst hS
    change WithScott.toScott x ∈ ((sSup 𝒟 : Gamma U) : Set (WithScott U)) at hxS
    rw [Closeds.coe_sSup] at hxS
    have hIci_open : IsOpen[scott U univ] (Ici x) := by
      rw [isOpen_scott_iff]
      refine ⟨IsUpperSet.Ici x, ?_⟩
      intro D hDne hDdir u hu hxu
      obtain ⟨d, hdD, hxd⟩ := hx (s := D) (u := u) hDne hDdir hu hxu
      exact ⟨d, hdD, hxd⟩
    obtain ⟨y, hyIci, hyU⟩ := mem_closure_iff.mp hxS _ hIci_open (le_rfl : x ≤ x)
    obtain ⟨_, ⟨F, hF𝒟, rfl⟩, hyF⟩ := mem_sUnion.mp hyU
    refine ⟨F, hF𝒟, ?_⟩
    exact (IsScott.isLowerSet_of_isClosed F.isClosed) hyIci hyF
  exact hSx

end Claims6to8

/-- **Theorem 4.11 (Claims 6–8)** (`arxiv:2609.39246`, lines 1254–1317): If $\Sigma \Gamma W$ is
sober for every Scott-closed $W \subseteq B_{\le n}$, then $\Sigma \Gamma P_2$ is sober. -/
theorem quasiSober_gamma_dcpoP2_of_levelSober
    (hlevel : ∀ W : Set BaseB, (∃ n : ℕ, W ⊆ leLevelSetB n) →
      IsClosed (WithScott.ofScott ⁻¹' W) → QuasiSober (WithScott (Gamma W))) :
    QuasiSober (WithScott (Gamma DcpoP2)) := by
  classical
  rw [quasiSober_withScott_iff_forall_isGreatest]
  intro 𝒜 h𝒜irr h𝒜cl
  let Uset : Set (WithScott DcpoP2) :=
    ⋃ F ∈ 𝒜, ((WithScott.ofScott F : Gamma DcpoP2) : Set (WithScott DcpoP2))
  have hUset_cl : IsClosed Uset := isClosed_sUnion_closeds h𝒜cl
  let U : Set DcpoP2 := WithScott.toScott ⁻¹' Uset
  have hUcl : IsClosed (WithScott.ofScott ⁻¹' U) := hUset_cl
  by_cases hUne : U.Nonempty
  · by_cases htop : DcpoP2.top ∈ U
    · obtain ⟨Ftop, hFtop𝒜, htopF⟩ := mem_iUnion₂.mp htop
      have hFtop_top : WithScott.ofScott Ftop = ⊤ := by
        ext x
        simp only [Closeds.coe_top, mem_univ, iff_true]
        exact (IsScott.isLowerSet_of_isClosed (WithScott.ofScott Ftop : Gamma DcpoP2).isClosed)
          (le_top : WithScott.ofScott x ≤ DcpoP2.top) htopF
      refine ⟨Ftop, hFtop𝒜, fun F _ ↦ ?_⟩
      change WithScott.ofScott F ≤ WithScott.ofScott Ftop
      rw [hFtop_top]
      exact le_top
    · have _ : Order.IsDirectedComplete U := isDirectedComplete_subtype_of_isClosed_scott hUcl
      let inclU : WithScott (Gamma U) → WithScott (Gamma DcpoP2) := fun G ↦
        WithScott.toScott ⟨WithScott.ofScott ⁻¹'
          ((Subtype.val : U → DcpoP2) '' (WithScott.toScott ⁻¹'
            ((WithScott.ofScott G : Gamma U) : Set (WithScott U)))),
          (isClosed_scott_subtype_iff_of_isClosed hUcl _).mp (WithScott.ofScott G).isClosed⟩
      let restU : WithScott (Gamma DcpoP2) → WithScott (Gamma U) := fun F ↦
        WithScott.toScott ⟨WithScott.ofScott ⁻¹'
          ((Subtype.val : U → DcpoP2) ⁻¹' (WithScott.toScott ⁻¹'
            ((WithScott.ofScott F : Gamma DcpoP2) : Set (WithScott DcpoP2)))), by
          rw [isClosed_scott_subtype_iff_of_isClosed hUcl]
          have heq : WithScott.ofScott ⁻¹' ((Subtype.val : U → DcpoP2) ''
              ((Subtype.val : U → DcpoP2) ⁻¹' (WithScott.toScott ⁻¹'
                ((WithScott.ofScott F : Gamma DcpoP2) : Set (WithScott DcpoP2))))) =
              (WithScott.ofScott ⁻¹' U) ∩
                ((WithScott.ofScott F : Gamma DcpoP2) : Set (WithScott DcpoP2)) := by
            ext x
            constructor
            · rintro ⟨⟨y, hyU⟩, hyF, hyx⟩
              have hyx' : WithScott.toScott y = x := congrArg WithScott.toScott hyx
              exact ⟨hyx' ▸ hyU, hyx' ▸ hyF⟩
            · rintro ⟨hxU, hxF⟩
              exact ⟨⟨WithScott.ofScott x, hxU⟩, hxF, rfl⟩
          rw [heq]
          exact hUcl.inter (WithScott.ofScott F : Gamma DcpoP2).isClosed⟩
      have hrest_incl : ∀ G : WithScott (Gamma U), restU (inclU G) = G := fun G ↦ by
        apply WithScott.ofScott.injective
        ext x
        change WithScott.toScott (WithScott.ofScott x).1 ∈
          ((WithScott.ofScott (inclU G) : Gamma DcpoP2) : Set (WithScott DcpoP2)) ↔
          x ∈ ((WithScott.ofScott G : Gamma U) : Set (WithScott U))
        constructor
        · rintro ⟨u, huG, hux⟩
          have heq : u = WithScott.ofScott x := Subtype.ext hux
          change WithScott.toScott (WithScott.ofScott x) ∈
            ((WithScott.ofScott G : Gamma U) : Set (WithScott U))
          rw [← heq]
          exact huG
        · intro hxG
          exact ⟨WithScott.ofScott x, hxG, rfl⟩
      have hincl_rest : ∀ F ∈ 𝒜, inclU (restU F) = F := fun F hF𝒜 ↦ by
        apply WithScott.ofScott.injective
        ext x
        constructor
        · rintro ⟨⟨u, _⟩, huF, hux⟩
          have hx : WithScott.toScott u = x := congrArg WithScott.toScott hux
          exact hx ▸ huF
        · intro hxF
          exact ⟨⟨WithScott.ofScott x, mem_iUnion₂.mpr ⟨F, hF𝒜, hxF⟩⟩, hxF, rfl⟩
      have hincl_cont : Continuous inclU := by
        let inclGamma : Gamma U → Gamma DcpoP2 := fun G ↦ ⟨WithScott.ofScott ⁻¹'
          ((Subtype.val : U → DcpoP2) '' (WithScott.toScott ⁻¹' (G : Set (WithScott U)))),
          (isClosed_scott_subtype_iff_of_isClosed hUcl _).mp G.isClosed⟩
        exact continuous_toScott_gamma_of_sSup inclGamma fun 𝒟 _ _ ↦ by
          refine ⟨?_, fun B hB ↦ ?_⟩
          · rintro _ ⟨G, hG, rfl⟩ _ ⟨u, huG, rfl⟩
            exact ⟨u, (le_sSup (mem_image_of_mem WithScott.ofScott hG)) huG, rfl⟩
          · rintro _ ⟨u, huS, rfl⟩
            have hBrest : sSup (WithScott.ofScott '' 𝒟) ≤ WithScott.ofScott (restU B) := by
              refine sSup_le ?_
              rintro _ ⟨G, hG𝒟, rfl⟩ x hxG
              exact hB (mem_image_of_mem inclU hG𝒟) ⟨WithScott.ofScott x, hxG, rfl⟩
            exact hBrest huS
      have hincl_closed : ∀ 𝒦 : Set (WithScott (Gamma U)),
          IsClosed 𝒦 → IsClosed (inclU '' 𝒦) := by
        intro 𝒦 h𝒦cl
        rw [isClosed_withScott_iff]
        refine ⟨?_, ?_⟩
        · rintro _ F hFle ⟨G, hG𝒦, rfl⟩
          have hFU : ∀ x ∈ ((WithScott.ofScott F : Gamma DcpoP2) : Set (WithScott DcpoP2)),
              WithScott.ofScott x ∈ U := by
            intro x hxF
            obtain ⟨u, _, hux⟩ := hFle hxF
            have hux' : WithScott.toScott u.1 = x := hux
            exact hux' ▸ u.2
          have heq : inclU (restU F) = F := by
            apply WithScott.ofScott.injective
            ext x
            constructor
            · rintro ⟨⟨u, _⟩, huF, hux⟩
              have hx : WithScott.toScott u = x := congrArg WithScott.toScott hux
              exact hx ▸ huF
            · intro hxF
              exact ⟨⟨WithScott.ofScott x, hFU x hxF⟩, hxF, rfl⟩
          refine ⟨restU F, (IsScott.isLowerSet_of_isClosed h𝒦cl) ?_ hG𝒦, heq⟩
          intro x hu
          obtain ⟨u, huG, humeq⟩ := hFle hu
          have heq' : u = WithScott.ofScott x := Subtype.ext humeq
          change x ∈ ((WithScott.ofScott G : Gamma U) : Set (WithScott U))
          rw [← WithScott.toScott_ofScott x, ← heq']
          exact huG
        · intro 𝒞 h𝒞ne h𝒞dir S hSlub h𝒞sub
          have hS : S = WithScott.toScott (sSup (WithScott.ofScott '' 𝒞)) :=
            hSlub.unique (isLUB_withScott_ofScott_sSup' 𝒞)
          subst hS
          have himg_ne : (restU '' 𝒞).Nonempty := h𝒞ne.image restU
          have himg_dir : DirectedOn (· ≤ ·) (restU '' 𝒞) := by
            rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
            obtain ⟨F₃, hF₃, h₁, h₂⟩ := h𝒞dir F₁ hF₁ F₂ hF₂
            exact ⟨restU F₃, ⟨F₃, hF₃, rfl⟩, fun x hu ↦ h₁ hu, fun x hu ↦ h₂ hu⟩
          have hsub𝒦 : restU '' 𝒞 ⊆ 𝒦 := by
            rintro _ ⟨F, hF𝒞, rfl⟩
            obtain ⟨G, hG𝒦, rfl⟩ := h𝒞sub hF𝒞
            simpa [hrest_incl] using hG𝒦
          let T : WithScott (Gamma U) :=
            WithScott.toScott (sSup (WithScott.ofScott '' (restU '' 𝒞)))
          have hTlub : IsLUB (restU '' 𝒞) T := isLUB_withScott_ofScott_sSup' (restU '' 𝒞)
          have hsup𝒦 : T ∈ 𝒦 :=
            (isClosed_withScott_iff.mp h𝒦cl).2 himg_ne himg_dir hTlub hsub𝒦
          have heqC : inclU '' (restU '' 𝒞) = 𝒞 := by
            ext F
            constructor
            · rintro ⟨_, ⟨F', hF'𝒞, rfl⟩, rfl⟩
              obtain ⟨G, _, rfl⟩ := h𝒞sub hF'𝒞
              simpa [hrest_incl] using hF'𝒞
            · intro hF𝒞
              obtain ⟨G, _, rfl⟩ := h𝒞sub hF𝒞
              exact ⟨G, ⟨inclU G, hF𝒞, hrest_incl G⟩, rfl⟩
          have hsc := (IsScott.scottContinuousOn_iff_continuous (D := univ)
            (fun _ _ _ ↦ trivial)).mpr hincl_cont
          have hLUB := hsc trivial himg_ne himg_dir hTlub
          rw [heqC] at hLUB
          exact ⟨T, hsup𝒦, hLUB.unique hSlub⟩
      let 𝒜U : Set (WithScott (Gamma U)) := restU '' 𝒜
      have h𝒜U_eq : 𝒜U = inclU ⁻¹' 𝒜 := by
        ext G
        constructor
        · rintro ⟨F, hF𝒜, rfl⟩
          change inclU (restU F) ∈ 𝒜
          rw [hincl_rest F hF𝒜]
          exact hF𝒜
        · intro hG𝒜
          exact ⟨inclU G, hG𝒜, hrest_incl G⟩
      have h𝒜U_cl : IsClosed 𝒜U := by
        rw [h𝒜U_eq]
        exact h𝒜cl.preimage hincl_cont
      have h𝒜_eq_img : 𝒜 = inclU '' 𝒜U := by
        ext F
        constructor
        · intro hF𝒜
          exact ⟨restU F, ⟨F, hF𝒜, rfl⟩, hincl_rest F hF𝒜⟩
        · rintro ⟨G, ⟨F, hF𝒜, rfl⟩, rfl⟩
          rwa [hincl_rest F hF𝒜]
      have h𝒜U_irr : IsIrreducible 𝒜U := by
        refine ⟨?_, ?_⟩
        · obtain ⟨F₀, hF₀𝒜⟩ := h𝒜irr.1
          exact ⟨restU F₀, F₀, hF₀𝒜, rfl⟩
        · intro O₁ O₂ hO₁ hO₂ ⟨G₁, hG₁𝒜U, hG₁O₁⟩ ⟨G₂, hG₂𝒜U, hG₂O₂⟩
          let C₁ := inclU '' (𝒜U \ O₁)
          let C₂ := inclU '' (𝒜U \ O₂)
          have hG₁_not_C₁ : inclU G₁ ∉ C₁ := by
            rintro ⟨G₁', ⟨_, hnotO₁⟩, heq⟩
            have hGeq : G₁ = G₁' := by rw [← hrest_incl G₁, ← heq, hrest_incl]
            exact hnotO₁ (hGeq ▸ hG₁O₁)
          have hG₂_not_C₂ : inclU G₂ ∉ C₂ := by
            rintro ⟨G₂', ⟨_, hnotO₂⟩, heq⟩
            have hGeq : G₂ = G₂' := by rw [← hrest_incl G₂, ← heq, hrest_incl]
            exact hnotO₂ (hGeq ▸ hG₂O₂)
          have hmem₁ : inclU G₁ ∈ 𝒜 := by rw [h𝒜_eq_img]; exact ⟨G₁, hG₁𝒜U, rfl⟩
          have hmem₂ : inclU G₂ ∈ 𝒜 := by rw [h𝒜_eq_img]; exact ⟨G₂, hG₂𝒜U, rfl⟩
          obtain ⟨F, hF𝒜, hFnC₁, hFnC₂⟩ :=
            h𝒜irr.isPreirreducible C₁ᶜ C₂ᶜ
              (hincl_closed _ (h𝒜U_cl.inter hO₁.isClosed_compl)).isOpen_compl
              (hincl_closed _ (h𝒜U_cl.inter hO₂.isClosed_compl)).isOpen_compl
              ⟨inclU G₁, hmem₁, hG₁_not_C₁⟩ ⟨inclU G₂, hmem₂, hG₂_not_C₂⟩
          rw [h𝒜_eq_img] at hF𝒜
          obtain ⟨G, hG𝒜U, rfl⟩ := hF𝒜
          have hGO₁ : G ∈ O₁ := by
            by_contra hnot
            exact hFnC₁ ⟨G, ⟨hG𝒜U, hnot⟩, rfl⟩
          have hGO₂ : G ∈ O₂ := by
            by_contra hnot
            exact hFnC₂ ⟨G, ⟨hG𝒜U, hnot⟩, rfl⟩
          exact ⟨G, hG𝒜U, hGO₁, hGO₂⟩
      have h𝒜U_cover : ∀ u : U, ∃ G ∈ 𝒜U,
          WithScott.toScott u ∈ ((WithScott.ofScott G : Gamma U) : Set (WithScott U)) := by
        intro u
        obtain ⟨F, hF𝒜, huF⟩ := mem_iUnion₂.mp u.2
        exact ⟨restU F, ⟨F, hF𝒜, rfl⟩, huF⟩
      let F₀ : Gamma U := Closeds.closure (WithScott.toScott '' baseSubU U)
      have hFN_mem : ∀ N : ℕ, 2 ≤ N →
          WithScott.toScott (Closeds.closure (WithScott.toScott '' openSliceU U N)) ∈ 𝒜U := by
        intro N hN
        have hZN_open : IsOpen[scott U univ] (openSliceU U N) :=
          isOpen_scott_openSliceU hUcl htop N
        have hZN_sob : QuasiSober (WithScott (Gamma (openSliceU U N))) :=
          quasiSober_gamma_openSliceU hUcl hlevel hN
        let qN : WithScott (Gamma U) → WithScott (Gamma (openSliceU U N)) := fun F ↦
          WithScott.toScott (restrictGammaU hZN_open (WithScott.ofScott F))
        let eN : WithScott (Gamma (openSliceU U N)) → WithScott (Gamma U) := fun G ↦
          WithScott.toScott (extendGammaU (WithScott.ofScott G))
        let ℰN : Set (WithScott (Gamma (openSliceU U N))) := closure (qN '' 𝒜U)
        have hℰN_irr : IsIrreducible ℰN :=
          (h𝒜U_irr.image qN (restrictGammaU_continuous hZN_open).continuousOn).closure
        obtain ⟨GN, hGN_ℰ, hGN_top⟩ :=
          (quasiSober_withScott_iff_forall_isGreatest.mp hZN_sob) ℰN hℰN_irr isClosed_closure
        have hGN_eq : WithScott.ofScott GN = ⊤ := by
          ext z
          simp only [Closeds.coe_top, mem_univ, iff_true]
          obtain ⟨F, hF𝒜U, hzF⟩ := h𝒜U_cover (WithScott.ofScott z).1
          have hle : qN F ≤ GN := hGN_top (subset_closure ⟨F, hF𝒜U, rfl⟩)
          exact hle hzF
        have hℰN_sub : ℰN ⊆ eN ⁻¹' 𝒜U := by
          refine closure_minimal ?_ (h𝒜U_cl.preimage (extendGammaU_continuous hZN_open))
          rintro _ ⟨F, hF𝒜U, rfl⟩
          exact (IsScott.isLowerSet_of_isClosed h𝒜U_cl)
            (extendGammaU_restrictGammaU_le hZN_open (WithScott.ofScott F)) hF𝒜U
        have hmem_eN : eN GN ∈ 𝒜U := hℰN_sub hGN_ℰ
        have heN_GN : eN GN =
            WithScott.toScott (Closeds.closure (WithScott.toScott '' openSliceU U N)) := by
          apply WithScott.ofScott.injective
          change extendGammaU (WithScott.ofScott GN) =
            Closeds.closure (WithScott.toScott '' openSliceU U N)
          rw [extendGammaU, hGN_eq]
          congr 1
          ext x
          exact ⟨fun ⟨z, _, hzx⟩ ↦ ⟨z.1, z.2, hzx⟩,
            fun ⟨u, huZN, hux⟩ ↦ ⟨⟨u, huZN⟩, trivial, hux⟩⟩
        rwa [heN_GN] at hmem_eN
      have hF₀_mem : WithScott.toScott F₀ ∈ 𝒜U := by
        let ℱ : Set (WithScott (Gamma U)) :=
          {G | ∃ N : ℕ, 2 ≤ N ∧
            G = WithScott.toScott (Closeds.closure (WithScott.toScott '' openSliceU U N))}
        have hℱne : ℱ.Nonempty := ⟨_, 2, le_rfl, rfl⟩
        have hℱdir : DirectedOn (· ≤ ·) ℱ := by
          rintro _ ⟨N₁, hN₁, rfl⟩ _ ⟨N₂, hN₂, rfl⟩
          refine ⟨_, ⟨max N₁ N₂, le_trans hN₁ (le_max_left N₁ N₂), rfl⟩, ?_, ?_⟩
          · exact Closeds.closure_le.mpr
              (subset_closure.trans' (image_mono (openSliceU_mono (le_max_left N₁ N₂))))
          · exact Closeds.closure_le.mpr
              (subset_closure.trans' (image_mono (openSliceU_mono (le_max_right N₁ N₂))))
        let Fsup : WithScott (Gamma U) := WithScott.toScott (sSup (WithScott.ofScott '' ℱ))
        have hFsup_lub : IsLUB ℱ Fsup := isLUB_withScott_ofScott_sSup' ℱ
        have hFsup_mem : Fsup ∈ 𝒜U :=
          (isClosed_withScott_iff.mp h𝒜U_cl).2 hℱne hℱdir hFsup_lub
            (by rintro _ ⟨N, hN, rfl⟩; exact hFN_mem N hN)
        have hF₀_le : F₀ ≤ WithScott.ofScott Fsup := by
          rw [Closeds.closure_le]
          rintro _ ⟨u, huV, rfl⟩
          have hu_un : u ∈ ⋃ (N : ℕ) (_ : 2 ≤ N), openSliceU U N := by
            rw [biUnion_openSliceU_eq_baseSubU hUcl htop]; exact huV
          obtain ⟨N, hN, huZN⟩ := mem_iUnion₂.mp hu_un
          have hle : Closeds.closure (WithScott.toScott '' openSliceU U N) ≤
              WithScott.ofScott Fsup :=
            le_sSup ⟨WithScott.toScott (Closeds.closure (WithScott.toScott '' openSliceU U N)),
              ⟨N, hN, rfl⟩, rfl⟩
          exact hle (subset_closure ⟨u, huZN, rfl⟩)
        exact (IsScott.isLowerSet_of_isClosed h𝒜U_cl) hF₀_le hFsup_mem
      have hcompact : ∀ x : U,
          WithScott.toScott x ∉ (F₀ : Set (WithScott U)) → IsCompactElement x := by
        intro x hxnotF₀ s u hsne hsdir hslub hxu
        by_contra! hno
        have hunots : u ∉ s := fun hus ↦ hno u hus hxu
        have huN : u ∈ nonPrincipalSups U :=
          (mem_nonPrincipalSups_iff).mpr ⟨s, hsne, hsdir, hslub, hunots⟩
        have huV : u ∈ baseSubU U := nonPrincipalSups_subset_baseSubU hUcl htop huN
        have huF₀ : WithScott.toScott u ∈ (F₀ : Set (WithScott U)) :=
          subset_closure ⟨u, huV, rfl⟩
        exact hxnotF₀ ((IsScott.isLowerSet_of_isClosed F₀.isClosed) hxu huF₀)
      let Rset : Set (WithScott U) := {t : WithScott U | t ∉ (F₀ : Set (WithScott U))}
      have hadd_mem : ∀ K : Gamma U, WithScott.toScott K ∈ 𝒜U →
          ∀ t ∈ Rset, WithScott.toScott (K ⊔ Closeds.closure {t}) ∈ 𝒜U := by
        intro K hK𝒜U t htR
        let ℋt : Set (WithScott (Gamma U)) :=
          {F | t ∈ ((WithScott.ofScott F : Gamma U) : Set (WithScott U))}
        have hℋt_open : IsOpen ℋt := isOpen_mem_gamma_of_isCompactElement (hcompact _ htR)
        have h𝒜ℋ_ne : (𝒜U ∩ ℋt).Nonempty := by
          obtain ⟨F, hF𝒜U, htF⟩ := h𝒜U_cover (WithScott.ofScott t)
          exact ⟨F, hF𝒜U, htF⟩
        have h𝒜ℋ_cl : closure (𝒜U ∩ ℋt) = 𝒜U := by
          refine Subset.antisymm (closure_minimal inter_subset_left h𝒜U_cl) fun J hJ𝒜U ↦ ?_
          rw [mem_closure_iff]
          intro 𝒪 h𝒪open hJ𝒪
          obtain ⟨F, hF𝒜U, hF𝒪, hFℋ⟩ :=
            h𝒜U_irr.isPreirreducible 𝒪 ℋt h𝒪open hℋt_open ⟨J, hJ𝒜U, hJ𝒪⟩
              ⟨h𝒜ℋ_ne.some, h𝒜ℋ_ne.some_mem.1, h𝒜ℋ_ne.some_mem.2⟩
          exact ⟨F, hF𝒪, hF𝒜U, hFℋ⟩
        have hsub : 𝒜U ∩ ℋt ⊆ (fun L : WithScott (Gamma U) ↦
            WithScott.toScott (WithScott.ofScott L ⊔ Closeds.closure {t})) ⁻¹' 𝒜U := by
          rintro F ⟨hF𝒜U, htF⟩
          have heq : (WithScott.ofScott F : Gamma U) ⊔ Closeds.closure {t} = WithScott.ofScott F :=
            sup_eq_left.mpr (Closeds.closure_le.mpr (singleton_subset_iff.mpr htF))
          simpa [heq] using hF𝒜U
        have hcl_sub : closure (𝒜U ∩ ℋt) ⊆ (fun L : WithScott (Gamma U) ↦
            WithScott.toScott (WithScott.ofScott L ⊔ Closeds.closure {t})) ⁻¹' 𝒜U :=
          closure_minimal hsub (h𝒜U_cl.preimage (addPrincipal_continuous t))
        rw [h𝒜ℋ_cl] at hcl_sub
        exact hcl_sub hK𝒜U
      let supPts : Finset (WithScott U) → Gamma U := fun T ↦
        T.sup fun t ↦ Closeds.closure ({t} : Set (WithScott U))
      have hfin_mem : ∀ T : Finset (WithScott U),
          (T : Set (WithScott U)) ⊆ Rset → WithScott.toScott (F₀ ⊔ supPts T) ∈ 𝒜U := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro _
          simpa [supPts] using hF₀_mem
        | @insert a T ha ih =>
          intro hT
          have haR : a ∈ Rset := hT (Finset.mem_insert_self a T)
          have hT' : (T : Set (WithScott U)) ⊆ Rset := fun x hx ↦ hT (Finset.mem_insert_of_mem hx)
          have hstep := hadd_mem _ (ih hT') a haR
          have heq : F₀ ⊔ supPts (insert a T) = (F₀ ⊔ supPts T) ⊔ Closeds.closure {a} := by
            simp only [supPts, Finset.sup_insert]
            ac_rfl
          simpa [heq] using hstep
      let ℬ : Set (WithScott (Gamma U)) :=
        {Q | ∃ T : Finset (WithScott U),
          (T : Set (WithScott U)) ⊆ Rset ∧ Q = WithScott.toScott (F₀ ⊔ supPts T)}
      have hℬne : ℬ.Nonempty := ⟨WithScott.toScott F₀, ∅, by simp, by simp [supPts]⟩
      have hℬdir : DirectedOn (· ≤ ·) ℬ := by
        rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩
        refine ⟨WithScott.toScott (F₀ ⊔ supPts (T₁ ∪ T₂)), ⟨T₁ ∪ T₂, ?_, rfl⟩, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_union.mp hx with hx₁ | hx₂
          · exact hT₁ hx₁
          · exact hT₂ hx₂
        · change F₀ ⊔ supPts T₁ ≤ F₀ ⊔ supPts (T₁ ∪ T₂)
          exact sup_le_sup_left (Finset.sup_mono Finset.subset_union_left) _
        · change F₀ ⊔ supPts T₂ ≤ F₀ ⊔ supPts (T₁ ∪ T₂)
          exact sup_le_sup_left (Finset.sup_mono Finset.subset_union_right) _
      have hℬlub : IsLUB ℬ (WithScott.toScott ⊤) := by
        refine ⟨fun _ _ ↦ ?_, fun B hB x _ ↦ ?_⟩
        · change _ ≤ (⊤ : Gamma U)
          exact le_top
        · by_cases hxF₀ : x ∈ (F₀ : Set (WithScott U))
          · have hle : WithScott.toScott F₀ ≤ B := hB ⟨∅, by simp, by simp [supPts]⟩
            exact hle hxF₀
          · have hle : WithScott.toScott (F₀ ⊔ supPts {x}) ≤ B :=
              hB ⟨{x}, by
                intro t ht
                rw [Finset.coe_singleton, mem_singleton_iff] at ht
                subst ht
                exact hxF₀, rfl⟩
            have hmem : x ∈ (F₀ ⊔ supPts {x} : Gamma U) :=
              Or.inr ((Finset.le_sup (f := fun t ↦ Closeds.closure ({t} : Set (WithScott U)))
                (Finset.mem_singleton_self x)) (subset_closure (mem_singleton x)))
            exact hle hmem
      have htopU_mem : WithScott.toScott (⊤ : Gamma U) ∈ 𝒜U :=
        (isClosed_withScott_iff.mp h𝒜U_cl).2 hℬne hℬdir hℬlub
          (by rintro _ ⟨T, hT, rfl⟩; exact hfin_mem T hT)
      refine ⟨inclU (WithScott.toScott ⊤), ?_, fun F hF𝒜 ↦ ?_⟩
      · rw [h𝒜U_eq] at htopU_mem
        exact htopU_mem
      · rw [← hincl_rest F hF𝒜]
        have hmono : inclU (restU F) ≤ inclU (WithScott.toScott ⊤) :=
          fun _ ⟨u, _, hux⟩ ↦ ⟨u, by simp, hux⟩
        exact hmono
  · obtain ⟨F₀, hF₀𝒜⟩ := h𝒜irr.1
    refine ⟨F₀, hF₀𝒜, fun F hF𝒜 ↦ ?_⟩
    change WithScott.ofScott F ≤ WithScott.ofScott F₀
    intro x hxF
    exact absurd ⟨WithScott.ofScott x, mem_iUnion₂.mpr ⟨F, hF𝒜, hxF⟩⟩ hUne

end Papers.arxiv_2609_39246
