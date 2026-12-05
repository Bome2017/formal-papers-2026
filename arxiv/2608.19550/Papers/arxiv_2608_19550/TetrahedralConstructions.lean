module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geertrui Van de Voorde, Ferdinando Zullo,
   "Weak arcs and applications to the DNA-based storage access problem", arXiv:2608.19550 (v1),
   https://arxiv.org/abs/2608.19550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19550.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Three-Dimensional Tetrahedral Weak Caps and Balanced Quasi-Arcs

Explicit algebraic constructions of spatial weak caps and balanced quasi-arcs supported on the
six edges of the standard fundamental tetrahedron in $\mathrm{PG}(3, F)$, together with the
structural theorem that every positive-parameter balanced quasi-arc in $\mathrm{PG}(3, F)$ is a
weak cap, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_19550.tetraEdgePoint12`–`Papers.arxiv_2608_19550.tetraEdgePoint34`:
  explicit $F^\times$-parametrizations of the six open edge interiors of the fundamental
  tetrahedron in $\mathrm{PG}(3, F)$, proved injective and bijective onto `edgeInterior`.
* `Papers.arxiv_2608_19550.tetraConfigSet`, `Papers.arxiv_2608_19550.ncard_tetraConfigSet`:
  tetrahedral configuration $\{P_0, P_1, P_2, P_3\} \cup \bigcup_{i < j} \mathcal{S}_{ij}$ and its
  exact cardinality and open-edge intersection counts.
* `Papers.arxiv_2608_19550.tetraWeakCap`, `Papers.arxiv_2608_19550.isWeakCap_tetraWeakCap`,
  `Papers.arxiv_2608_19550.ncard_tetraWeakCap`,
  `Papers.arxiv_2608_19550.exists_tetraWeakCap_odd`: subgroup-based weak cap of size
  $2(q + 1 + |H|)$, specialized to odd $q$ via nonzero squares to size $3q + 1$.
* `Papers.arxiv_2608_19550.tetraNonsquareCap`: symmetric nonsquare weak cap of size $3q + 1$
  (`isWeakCap_tetraNonsquareCap`, `ncard_tetraNonsquareCap`).
* `Papers.arxiv_2608_19550.tetraWeakArc`: coset balanced quasi-arc of parameter $(q - 1) / 4$
  and size $(3q + 5) / 2$ for $q \equiv 1 \pmod{4}$ (`isBalancedQuasiArc_tetraWeakArc`,
  `ncard_tetraWeakArc`, `exists_tetraWeakArc_of_card_mod_four_eq_one`,
  `exists_isBalancedQuasiArc_pg_three_zmod_seventeen`).
* `Papers.arxiv_2608_19550.IsBalancedQuasiArc.isWeakCap_pg_three`: every balanced quasi-arc of
  parameter $a \ge 1$ in $\mathrm{PG}(3, F)$ is automatically a weak cap.

## Source correspondence

Citing `arxivversion19Aug.tex` (`arXiv:2608.19550v1`):
Section 2.3.1 (, Proposition ), Section 2.3.2
(, Proposition ), Section 4.2, and Section 5 (, $\mathbb{F}_{17}$).
-/

public section

namespace Papers.arxiv_2608_19550

open scoped Pointwise

/-! ### Tetrahedral Edge Parametrizations and Configuration Sets in $\mathrm{PG}(3, F)$ -/

section TetrahedralEdgeParametrizations

private lemma stdEdgeVec_ne_zero {n : ℕ} {F : Type*} [Field F] (i j : Fin (n + 1)) (u : F)
    (hij : i ≠ j) :
    (Pi.single i (1 : F) + u • Pi.single j (1 : F) : Fin (n + 1) → F) ≠ 0 := fun h0 ↦
  one_ne_zero (α := F) (by simpa [Pi.single_eq_of_ne hij] using congr_fun h0 i)

private def stdEdgePoint {n : ℕ} {F : Type*} [Field F] {i j : Fin (n + 1)} (hij : i ≠ j)
    (u : Fˣ) : PG n F :=
  Projectivization.mk F (Pi.single i (1 : F) + (u : F) • Pi.single j (1 : F))
    (stdEdgeVec_ne_zero i j (u : F) hij)

private lemma injective_stdEdgePoint {n : ℕ} {F : Type*} [Field F] {i j : Fin (n + 1)}
    (hij : i ≠ j) : Function.Injective (stdEdgePoint (F := F) hij) := fun _ _ hu ↦ by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp hu
  have hc1 : c = 1 := by simpa [Pi.single_eq_of_ne hij] using congr_fun hc i
  ext; simpa [hc1, Pi.single_eq_of_ne hij.symm] using (congr_fun hc j).symm

private lemma pointSupport_stdEdgePoint {n : ℕ} {F : Type*} [Field F] {i j : Fin (n + 1)}
    (hij : i ≠ j) (u : Fˣ) : pointSupport (stdEdgePoint hij u) = {i, j} := by
  ext k; rw [stdEdgePoint, mem_pointSupport_mk_iff, Finset.mem_insert, Finset.mem_singleton]
  by_cases hki : k = i
  · subst hki; simp [Pi.single_eq_of_ne hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Pi.single_eq_of_ne hij.symm, u.ne_zero]
    · simp [hki, hkj]

private lemma stdEdgePoint_mem_edgeInterior {n : ℕ} {F : Type*} [Field F] {i j : Fin (n + 1)}
    (hij : i ≠ j) (u : Fˣ) : stdEdgePoint hij u ∈ edgeInterior (fundamentalPoint n F) i j := by
  have hsize : supportSize (stdEdgePoint hij u) = 2 := by
    rw [supportSize_def, pointSupport_stdEdgePoint hij u, Finset.card_pair hij]
  rw [mem_edgeInterior_iff]
  refine ⟨?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [stdEdgePoint, ← Projectivization.Subspace.mem_submodule_iff _
        (stdEdgeVec_ne_zero i j (u : F) hij), Projectivization.submodule_joinLine,
      fundamentalPoint_def, fundamentalPoint_def, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
      (Submodule.smul_mem _ (u : F) (Submodule.mem_span_singleton_self _))
  · have h := congr_arg supportSize h1; rw [hsize, supportSize_fundamentalPoint] at h; omega
  · have h := congr_arg supportSize h2; rw [hsize, supportSize_fundamentalPoint] at h; omega

private lemma range_stdEdgePoint {n : ℕ} {F : Type*} [Field F] {i j : Fin (n + 1)} (hij : i ≠ j) :
    Set.range (stdEdgePoint (F := F) hij) = edgeInterior (fundamentalPoint n F) i j := by
  refine Set.Subset.antisymm (by rintro _ ⟨u, rfl⟩; exact stdEdgePoint_mem_edgeInterior hij u)
    fun Q hQ ↦ ?_
  rcases mem_edgeInterior_iff.mp hQ with ⟨hQL, hQi, hQj⟩
  have hmem : Q.rep ∈ (F ∙ (Pi.single i (1 : F) : Fin (n + 1) → F)) ⊔
      (F ∙ (Pi.single j (1 : F) : Fin (n + 1) → F)) := by
    have hsub := (Projectivization.Subspace.mem_submodule_iff
      (Projectivization.joinLine (fundamentalPoint n F i) (fundamentalPoint n F j))
      Q.rep_ne_zero).mpr (by rwa [Q.mk_rep])
    simpa only [Projectivization.submodule_joinLine, fundamentalPoint_def,
      Projectivization.submodule_mk] using hsub
  obtain ⟨_, hu, _, hv, huv⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have hα : α ≠ 0 := by
    rintro rfl; rw [zero_smul, zero_add] at huv
    exact hQj (by
      rw [← Q.mk_rep, fundamentalPoint_def, Projectivization.mk_eq_mk_iff']; exact ⟨β, huv⟩)
  have hβ : β ≠ 0 := by
    rintro rfl; rw [zero_smul, add_zero] at huv
    exact hQi (by
      rw [← Q.mk_rep, fundamentalPoint_def, Projectivization.mk_eq_mk_iff']; exact ⟨α, huv⟩)
  refine ⟨Units.mk0 (α⁻¹ * β) (mul_ne_zero (inv_ne_zero hα) hβ), ?_⟩
  rw [stdEdgePoint, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨α⁻¹, by rw [← huv, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul]; rfl⟩

/-- Open-edge point $[1 : -a : 0 : 0] \in \mathrm{PG}(3, F)$ on the edge $P_0 \vee P_1$. -/
@[expose] def tetraEdgePoint12 {F : Type*} [Field F] (a : Fˣ) : PG 3 F :=
  Projectivization.mk F ![1, -(a : F), 0, 0]
    (by intro h; exact one_ne_zero (α := F) (by simpa using congr_fun h 0))
/-- Explicit homogeneous-coordinate unfolding of `tetraEdgePoint12`. -/
theorem tetraEdgePoint12_def {F : Type*} [Field F] (a : Fˣ) :
    tetraEdgePoint12 a = Projectivization.mk F ![1, -(a : F), 0, 0]
      (by intro h; exact one_ne_zero (α := F) (by simpa using congr_fun h 0)) := rfl
/-- Open-edge point $[1 : 0 : b : 0] \in \mathrm{PG}(3, F)$ on the edge $P_0 \vee P_2$. -/
@[expose] def tetraEdgePoint13 {F : Type*} [Field F] (b : Fˣ) : PG 3 F :=
  Projectivization.mk F ![1, 0, (b : F), 0]
    (by intro h; exact one_ne_zero (α := F) (by simpa using congr_fun h 0))
/-- Explicit homogeneous-coordinate unfolding of `tetraEdgePoint13`. -/
theorem tetraEdgePoint13_def {F : Type*} [Field F] (b : Fˣ) :
    tetraEdgePoint13 b = Projectivization.mk F ![1, 0, (b : F), 0]
      (by intro h; exact one_ne_zero (α := F) (by simpa using congr_fun h 0)) := rfl
/-- Open-edge point $[1 : 0 : 0 : c] \in \mathrm{PG}(3, F)$ on the edge $P_0 \vee P_3$. -/
@[expose] def tetraEdgePoint14 {F : Type*} [Field F] (c : Fˣ) : PG 3 F :=
  Projectivization.mk F ![1, 0, 0, (c : F)]
    (by intro h; exact one_ne_zero (α := F) (by simpa using congr_fun h 0))
/-- Explicit homogeneous-coordinate unfolding of `tetraEdgePoint14`. -/
theorem tetraEdgePoint14_def {F : Type*} [Field F] (c : Fˣ) :
    tetraEdgePoint14 c = Projectivization.mk F ![1, 0, 0, (c : F)]
      (by intro h; exact one_ne_zero (α := F) (by simpa using congr_fun h 0)) := rfl
/-- Open-edge point $[0 : 1 : d : 0] \in \mathrm{PG}(3, F)$ on the edge $P_1 \vee P_2$. -/
@[expose] def tetraEdgePoint23 {F : Type*} [Field F] (d : Fˣ) : PG 3 F :=
  Projectivization.mk F ![0, 1, (d : F), 0]
    (by intro h; exact one_ne_zero (α := F) (by simpa using congr_fun h 1))
/-- Explicit homogeneous-coordinate unfolding of `tetraEdgePoint23`. -/
theorem tetraEdgePoint23_def {F : Type*} [Field F] (d : Fˣ) :
    tetraEdgePoint23 d = Projectivization.mk F ![0, 1, (d : F), 0]
      (by intro h; exact one_ne_zero (α := F) (by simpa using congr_fun h 1)) := rfl
/-- Open-edge point $[0 : 1 : 0 : e] \in \mathrm{PG}(3, F)$ on the edge $P_1 \vee P_3$. -/
@[expose] def tetraEdgePoint24 {F : Type*} [Field F] (e : Fˣ) : PG 3 F :=
  Projectivization.mk F ![0, 1, 0, (e : F)]
    (by intro h; exact one_ne_zero (α := F) (by simpa using congr_fun h 1))
/-- Explicit homogeneous-coordinate unfolding of `tetraEdgePoint24`. -/
theorem tetraEdgePoint24_def {F : Type*} [Field F] (e : Fˣ) :
    tetraEdgePoint24 e = Projectivization.mk F ![0, 1, 0, (e : F)]
      (by intro h; exact one_ne_zero (α := F) (by simpa using congr_fun h 1)) := rfl
/-- Open-edge point $[0 : 0 : 1 : -f] \in \mathrm{PG}(3, F)$ on the edge $P_2 \vee P_3$. -/
@[expose] def tetraEdgePoint34 {F : Type*} [Field F] (f : Fˣ) : PG 3 F :=
  Projectivization.mk F ![0, 0, 1, -(f : F)]
    (by intro h; exact one_ne_zero (α := F) (by simpa using congr_fun h 2))
/-- Explicit homogeneous-coordinate unfolding of `tetraEdgePoint34`. -/
theorem tetraEdgePoint34_def {F : Type*} [Field F] (f : Fˣ) :
    tetraEdgePoint34 f = Projectivization.mk F ![0, 0, 1, -(f : F)]
      (by intro h; exact one_ne_zero (α := F) (by simpa using congr_fun h 2)) := rfl

private lemma tetraEdgePoint12_eq_std {F : Type*} [Field F] (a : Fˣ) :
    tetraEdgePoint12 a = stdEdgePoint (by decide : (0 : Fin 4) ≠ 1) (-a) := by
  rw [tetraEdgePoint12_def, stdEdgePoint, Projectivization.mk_eq_mk_iff']
  exact ⟨1, funext fun k ↦ by fin_cases k <;> simp⟩
private lemma tetraEdgePoint13_eq_std {F : Type*} [Field F] (b : Fˣ) :
    tetraEdgePoint13 b = stdEdgePoint (by decide : (0 : Fin 4) ≠ 2) b := by
  rw [tetraEdgePoint13_def, stdEdgePoint, Projectivization.mk_eq_mk_iff']
  exact ⟨1, funext fun k ↦ by fin_cases k <;> simp⟩
private lemma tetraEdgePoint14_eq_std {F : Type*} [Field F] (c : Fˣ) :
    tetraEdgePoint14 c = stdEdgePoint (by decide : (0 : Fin 4) ≠ 3) c := by
  rw [tetraEdgePoint14_def, stdEdgePoint, Projectivization.mk_eq_mk_iff']
  exact ⟨1, funext fun k ↦ by fin_cases k <;> simp⟩
private lemma tetraEdgePoint23_eq_std {F : Type*} [Field F] (d : Fˣ) :
    tetraEdgePoint23 d = stdEdgePoint (by decide : (1 : Fin 4) ≠ 2) d := by
  rw [tetraEdgePoint23_def, stdEdgePoint, Projectivization.mk_eq_mk_iff']
  exact ⟨1, funext fun k ↦ by fin_cases k <;> simp⟩
private lemma tetraEdgePoint24_eq_std {F : Type*} [Field F] (e : Fˣ) :
    tetraEdgePoint24 e = stdEdgePoint (by decide : (1 : Fin 4) ≠ 3) e := by
  rw [tetraEdgePoint24_def, stdEdgePoint, Projectivization.mk_eq_mk_iff']
  exact ⟨1, funext fun k ↦ by fin_cases k <;> simp⟩
private lemma tetraEdgePoint34_eq_std {F : Type*} [Field F] (f : Fˣ) :
    tetraEdgePoint34 f = stdEdgePoint (by decide : (2 : Fin 4) ≠ 3) (-f) := by
  rw [tetraEdgePoint34_def, stdEdgePoint, Projectivization.mk_eq_mk_iff']
  exact ⟨1, funext fun k ↦ by fin_cases k <;> simp⟩

/-- The edge parametrization `tetraEdgePoint12` is injective. -/
theorem injective_tetraEdgePoint12 (F : Type*) [Field F] :
    Function.Injective (tetraEdgePoint12 (F := F)) := fun _ _ h ↦
  neg_injective <| injective_stdEdgePoint (by decide : (0 : Fin 4) ≠ 1) <| by
    rwa [← tetraEdgePoint12_eq_std, ← tetraEdgePoint12_eq_std]
/-- The edge parametrization `tetraEdgePoint13` is injective. -/
theorem injective_tetraEdgePoint13 (F : Type*) [Field F] :
    Function.Injective (tetraEdgePoint13 (F := F)) := fun _ _ h ↦
  injective_stdEdgePoint (by decide : (0 : Fin 4) ≠ 2) <| by
    rwa [← tetraEdgePoint13_eq_std, ← tetraEdgePoint13_eq_std]
/-- The edge parametrization `tetraEdgePoint14` is injective. -/
theorem injective_tetraEdgePoint14 (F : Type*) [Field F] :
    Function.Injective (tetraEdgePoint14 (F := F)) := fun _ _ h ↦
  injective_stdEdgePoint (by decide : (0 : Fin 4) ≠ 3) <| by
    rwa [← tetraEdgePoint14_eq_std, ← tetraEdgePoint14_eq_std]
/-- The edge parametrization `tetraEdgePoint23` is injective. -/
theorem injective_tetraEdgePoint23 (F : Type*) [Field F] :
    Function.Injective (tetraEdgePoint23 (F := F)) := fun _ _ h ↦
  injective_stdEdgePoint (by decide : (1 : Fin 4) ≠ 2) <| by
    rwa [← tetraEdgePoint23_eq_std, ← tetraEdgePoint23_eq_std]
/-- The edge parametrization `tetraEdgePoint24` is injective. -/
theorem injective_tetraEdgePoint24 (F : Type*) [Field F] :
    Function.Injective (tetraEdgePoint24 (F := F)) := fun _ _ h ↦
  injective_stdEdgePoint (by decide : (1 : Fin 4) ≠ 3) <| by
    rwa [← tetraEdgePoint24_eq_std, ← tetraEdgePoint24_eq_std]
/-- The edge parametrization `tetraEdgePoint34` is injective. -/
theorem injective_tetraEdgePoint34 (F : Type*) [Field F] :
    Function.Injective (tetraEdgePoint34 (F := F)) := fun _ _ h ↦
  neg_injective <| injective_stdEdgePoint (by decide : (2 : Fin 4) ≠ 3) <| by
    rwa [← tetraEdgePoint34_eq_std, ← tetraEdgePoint34_eq_std]

private lemma tetraEdgePoint12_mem {F : Type*} [Field F] (a : Fˣ) :
    tetraEdgePoint12 a ∈ edgeInterior (fundamentalPoint 3 F) 0 1 :=
  tetraEdgePoint12_eq_std a ▸ stdEdgePoint_mem_edgeInterior _ (-a)
private lemma tetraEdgePoint13_mem {F : Type*} [Field F] (b : Fˣ) :
    tetraEdgePoint13 b ∈ edgeInterior (fundamentalPoint 3 F) 0 2 :=
  tetraEdgePoint13_eq_std b ▸ stdEdgePoint_mem_edgeInterior _ b
private lemma tetraEdgePoint14_mem {F : Type*} [Field F] (c : Fˣ) :
    tetraEdgePoint14 c ∈ edgeInterior (fundamentalPoint 3 F) 0 3 :=
  tetraEdgePoint14_eq_std c ▸ stdEdgePoint_mem_edgeInterior _ c
private lemma tetraEdgePoint23_mem {F : Type*} [Field F] (d : Fˣ) :
    tetraEdgePoint23 d ∈ edgeInterior (fundamentalPoint 3 F) 1 2 :=
  tetraEdgePoint23_eq_std d ▸ stdEdgePoint_mem_edgeInterior _ d
private lemma tetraEdgePoint24_mem {F : Type*} [Field F] (e : Fˣ) :
    tetraEdgePoint24 e ∈ edgeInterior (fundamentalPoint 3 F) 1 3 :=
  tetraEdgePoint24_eq_std e ▸ stdEdgePoint_mem_edgeInterior _ e
private lemma tetraEdgePoint34_mem {F : Type*} [Field F] (f : Fˣ) :
    tetraEdgePoint34 f ∈ edgeInterior (fundamentalPoint 3 F) 2 3 :=
  tetraEdgePoint34_eq_std f ▸ stdEdgePoint_mem_edgeInterior _ (-f)

/-- The range of `tetraEdgePoint12` equals `edgeInterior (fundamentalPoint 3 F) 0 1`. -/
theorem range_tetraEdgePoint12 (F : Type*) [Field F] :
    Set.range (tetraEdgePoint12 (F := F)) = edgeInterior (fundamentalPoint 3 F) 0 1 := by
  rw [← range_stdEdgePoint (by decide : (0 : Fin 4) ≠ 1)]; ext Q
  simp only [Set.mem_range, tetraEdgePoint12_eq_std]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨-a, ha⟩, fun ⟨u, hu⟩ ↦ ⟨-u, by simpa using hu⟩⟩
/-- The range of `tetraEdgePoint13` equals `edgeInterior (fundamentalPoint 3 F) 0 2`. -/
theorem range_tetraEdgePoint13 (F : Type*) [Field F] :
    Set.range (tetraEdgePoint13 (F := F)) = edgeInterior (fundamentalPoint 3 F) 0 2 := by
  rw [← range_stdEdgePoint (by decide : (0 : Fin 4) ≠ 2)]; ext Q; simp [tetraEdgePoint13_eq_std]
/-- The range of `tetraEdgePoint14` equals `edgeInterior (fundamentalPoint 3 F) 0 3`. -/
theorem range_tetraEdgePoint14 (F : Type*) [Field F] :
    Set.range (tetraEdgePoint14 (F := F)) = edgeInterior (fundamentalPoint 3 F) 0 3 := by
  rw [← range_stdEdgePoint (by decide : (0 : Fin 4) ≠ 3)]; ext Q; simp [tetraEdgePoint14_eq_std]
/-- The range of `tetraEdgePoint23` equals `edgeInterior (fundamentalPoint 3 F) 1 2`. -/
theorem range_tetraEdgePoint23 (F : Type*) [Field F] :
    Set.range (tetraEdgePoint23 (F := F)) = edgeInterior (fundamentalPoint 3 F) 1 2 := by
  rw [← range_stdEdgePoint (by decide : (1 : Fin 4) ≠ 2)]; ext Q; simp [tetraEdgePoint23_eq_std]
/-- The range of `tetraEdgePoint24` equals `edgeInterior (fundamentalPoint 3 F) 1 3`. -/
theorem range_tetraEdgePoint24 (F : Type*) [Field F] :
    Set.range (tetraEdgePoint24 (F := F)) = edgeInterior (fundamentalPoint 3 F) 1 3 := by
  rw [← range_stdEdgePoint (by decide : (1 : Fin 4) ≠ 3)]; ext Q; simp [tetraEdgePoint24_eq_std]
/-- The range of `tetraEdgePoint34` equals `edgeInterior (fundamentalPoint 3 F) 2 3`. -/
theorem range_tetraEdgePoint34 (F : Type*) [Field F] :
    Set.range (tetraEdgePoint34 (F := F)) = edgeInterior (fundamentalPoint 3 F) 2 3 := by
  rw [← range_stdEdgePoint (by decide : (2 : Fin 4) ≠ 3)]; ext Q
  simp only [Set.mem_range, tetraEdgePoint34_eq_std]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨-f, hf⟩, fun ⟨u, hu⟩ ↦ ⟨-u, by simpa using hu⟩⟩

/-- Bijection of `tetraEdgePoint12` onto `edgeInterior (fundamentalPoint 3 F) 0 1`. -/
theorem bijOn_tetraEdgePoint12 (F : Type*) [Field F] :
    Set.BijOn (tetraEdgePoint12 (F := F)) Set.univ (edgeInterior (fundamentalPoint 3 F) 0 1) :=
  ⟨fun a _ ↦ tetraEdgePoint12_mem a, (injective_tetraEdgePoint12 F).injOn, fun _ hQ ↦ by
    obtain ⟨a, rfl⟩ := (range_tetraEdgePoint12 F).symm ▸ hQ; exact ⟨a, trivial, rfl⟩⟩
/-- Bijection of `tetraEdgePoint13` onto `edgeInterior (fundamentalPoint 3 F) 0 2`. -/
theorem bijOn_tetraEdgePoint13 (F : Type*) [Field F] :
    Set.BijOn (tetraEdgePoint13 (F := F)) Set.univ (edgeInterior (fundamentalPoint 3 F) 0 2) :=
  ⟨fun b _ ↦ tetraEdgePoint13_mem b, (injective_tetraEdgePoint13 F).injOn, fun _ hQ ↦ by
    obtain ⟨b, rfl⟩ := (range_tetraEdgePoint13 F).symm ▸ hQ; exact ⟨b, trivial, rfl⟩⟩
/-- Bijection of `tetraEdgePoint14` onto `edgeInterior (fundamentalPoint 3 F) 0 3`. -/
theorem bijOn_tetraEdgePoint14 (F : Type*) [Field F] :
    Set.BijOn (tetraEdgePoint14 (F := F)) Set.univ (edgeInterior (fundamentalPoint 3 F) 0 3) :=
  ⟨fun c _ ↦ tetraEdgePoint14_mem c, (injective_tetraEdgePoint14 F).injOn, fun _ hQ ↦ by
    obtain ⟨c, rfl⟩ := (range_tetraEdgePoint14 F).symm ▸ hQ; exact ⟨c, trivial, rfl⟩⟩
/-- Bijection of `tetraEdgePoint23` onto `edgeInterior (fundamentalPoint 3 F) 1 2`. -/
theorem bijOn_tetraEdgePoint23 (F : Type*) [Field F] :
    Set.BijOn (tetraEdgePoint23 (F := F)) Set.univ (edgeInterior (fundamentalPoint 3 F) 1 2) :=
  ⟨fun d _ ↦ tetraEdgePoint23_mem d, (injective_tetraEdgePoint23 F).injOn, fun _ hQ ↦ by
    obtain ⟨d, rfl⟩ := (range_tetraEdgePoint23 F).symm ▸ hQ; exact ⟨d, trivial, rfl⟩⟩
/-- Bijection of `tetraEdgePoint24` onto `edgeInterior (fundamentalPoint 3 F) 1 3`. -/
theorem bijOn_tetraEdgePoint24 (F : Type*) [Field F] :
    Set.BijOn (tetraEdgePoint24 (F := F)) Set.univ (edgeInterior (fundamentalPoint 3 F) 1 3) :=
  ⟨fun e _ ↦ tetraEdgePoint24_mem e, (injective_tetraEdgePoint24 F).injOn, fun _ hQ ↦ by
    obtain ⟨e, rfl⟩ := (range_tetraEdgePoint24 F).symm ▸ hQ; exact ⟨e, trivial, rfl⟩⟩
/-- Bijection of `tetraEdgePoint34` onto `edgeInterior (fundamentalPoint 3 F) 2 3`. -/
theorem bijOn_tetraEdgePoint34 (F : Type*) [Field F] :
    Set.BijOn (tetraEdgePoint34 (F := F)) Set.univ (edgeInterior (fundamentalPoint 3 F) 2 3) :=
  ⟨fun f _ ↦ tetraEdgePoint34_mem f, (injective_tetraEdgePoint34 F).injOn, fun _ hQ ↦ by
    obtain ⟨f, rfl⟩ := (range_tetraEdgePoint34 F).symm ▸ hQ; exact ⟨f, trivial, rfl⟩⟩

/-- Tetrahedral point configuration in $\mathrm{PG}(3, F)$ formed by the four standard fundamental
points together with the images of six parameter subsets $A_{ij} \subseteq F^\times$ along the six
open edges of the fundamental tetrahedron. -/
@[expose] def tetraConfigSet {F : Type*} [Field F]
    (A12 A13 A14 A23 A24 A34 : Set Fˣ) : Set (PG 3 F) :=
  Set.range (fundamentalPoint 3 F) ∪
    (tetraEdgePoint12 '' A12) ∪ (tetraEdgePoint13 '' A13) ∪ (tetraEdgePoint14 '' A14) ∪
    (tetraEdgePoint23 '' A23) ∪ (tetraEdgePoint24 '' A24) ∪ (tetraEdgePoint34 '' A34)

/-- Explicit unfolding of `tetraConfigSet`. -/
theorem tetraConfigSet_def {F : Type*} [Field F] (A12 A13 A14 A23 A24 A34 : Set Fˣ) :
    tetraConfigSet A12 A13 A14 A23 A24 A34 =
      Set.range (fundamentalPoint 3 F) ∪
        (tetraEdgePoint12 '' A12) ∪ (tetraEdgePoint13 '' A13) ∪ (tetraEdgePoint14 '' A14) ∪
        (tetraEdgePoint23 '' A23) ∪ (tetraEdgePoint24 '' A24) ∪ (tetraEdgePoint34 '' A34) := rfl

/-- Every standard fundamental point $P_i$ lies in `tetraConfigSet`. -/
@[simp]
theorem fundamentalPoint_mem_tetraConfigSet {F : Type*} [Field F]
    (A12 A13 A14 A23 A24 A34 : Set Fˣ) (i : Fin 4) :
    fundamentalPoint 3 F i ∈ tetraConfigSet A12 A13 A14 A23 A24 A34 :=
  Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl ⟨i, rfl⟩

private def edgeEndpoints : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3)
private lemma edgeEndpoints_lt (k : Fin 6) : (edgeEndpoints k).1 < (edgeEndpoints k).2 := by
  fin_cases k <;> decide
private lemma edgeEndpoints_injective : Function.Injective edgeEndpoints := by
  intro k₁ k₂; fin_cases k₁ <;> fin_cases k₂ <;> decide

private lemma exists_edgeEndpoints_of_lt (u v : Fin 4) (huv : u < v) :
    ∃ k : Fin 6, edgeEndpoints k = (u, v) := by
  fin_cases u <;> fin_cases v
  all_goals try exact absurd huv (by decide)
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

private def tetraEdgePiece {F : Type*} [Field F]
    (A12 A13 A14 A23 A24 A34 : Set Fˣ) : Fin 6 → Set (PG 3 F)
  | 0 => tetraEdgePoint12 '' A12 | 1 => tetraEdgePoint13 '' A13
  | 2 => tetraEdgePoint14 '' A14 | 3 => tetraEdgePoint23 '' A23
  | 4 => tetraEdgePoint24 '' A24 | 5 => tetraEdgePoint34 '' A34

private lemma tetraConfigSet_eq_range_union_iUnion {F : Type*} [Field F]
    (A12 A13 A14 A23 A24 A34 : Set Fˣ) :
    tetraConfigSet A12 A13 A14 A23 A24 A34 =
      Set.range (fundamentalPoint 3 F) ∪ ⋃ k : Fin 6, tetraEdgePiece A12 A13 A14 A23 A24 A34 k := by
  ext x; simp only [tetraConfigSet_def, Set.mem_union, Set.mem_iUnion, Fin.exists_fin_succ,
    Fin.isValue, IsEmpty.exists_iff, or_false, tetraEdgePiece]; tauto

private lemma tetraEdgePiece_subset_edgeInterior {F : Type*} [Field F]
    (A12 A13 A14 A23 A24 A34 : Set Fˣ) (k : Fin 6) :
    tetraEdgePiece A12 A13 A14 A23 A24 A34 k ⊆
      edgeInterior (fundamentalPoint 3 F) (edgeEndpoints k).1 (edgeEndpoints k).2 := by
  fin_cases k
  · rintro _ ⟨a, _, rfl⟩; exact tetraEdgePoint12_mem a
  · rintro _ ⟨b, _, rfl⟩; exact tetraEdgePoint13_mem b
  · rintro _ ⟨c, _, rfl⟩; exact tetraEdgePoint14_mem c
  · rintro _ ⟨d, _, rfl⟩; exact tetraEdgePoint23_mem d
  · rintro _ ⟨e, _, rfl⟩; exact tetraEdgePoint24_mem e
  · rintro _ ⟨f, _, rfl⟩; exact tetraEdgePoint34_mem f

private lemma disjoint_edgeInterior_distinct_ordered {F : Type*} [Field F]
    {i j k l : Fin 4} (hij : i < j) (hkl : k < l) (hne : (i, j) ≠ (k, l)) :
    Disjoint (edgeInterior (fundamentalPoint 3 F) i j)
      (edgeInterior (fundamentalPoint 3 F) k l) := by
  refine disjoint_edgeInterior_of_ne (independent_fundamentalPoint 3 F) hij.ne hkl.ne fun hset ↦
    hne ?_
  have hi : i ∈ ({k, l} : Set (Fin 4)) := hset ▸ Set.mem_insert i {j}
  have hj : j ∈ ({k, l} : Set (Fin 4)) := hset ▸ Set.mem_insert_of_mem i rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact (hij.ne rfl).elim
  · rfl
  · exact (lt_asymm hij hkl).elim
  · exact (hij.ne rfl).elim

private lemma disjoint_tetraEdgePiece_of_ne {F : Type*} [Field F]
    (A12 A13 A14 A23 A24 A34 : Set Fˣ) {k₁ k₂ : Fin 6} (hk : k₁ ≠ k₂) :
    Disjoint (tetraEdgePiece A12 A13 A14 A23 A24 A34 k₁)
      (tetraEdgePiece A12 A13 A14 A23 A24 A34 k₂) :=
  (disjoint_edgeInterior_distinct_ordered (edgeEndpoints_lt k₁) (edgeEndpoints_lt k₂)
    (edgeEndpoints_injective.ne hk)).mono
    (tetraEdgePiece_subset_edgeInterior _ _ _ _ _ _ k₁)
    (tetraEdgePiece_subset_edgeInterior _ _ _ _ _ _ k₂)

private lemma disjoint_tetraEdgePiece_range {F : Type*} [Field F]
    (A12 A13 A14 A23 A24 A34 : Set Fˣ) (k : Fin 6) :
    Disjoint (tetraEdgePiece A12 A13 A14 A23 A24 A34 k) (Set.range (fundamentalPoint 3 F)) :=
  (disjoint_edgeInterior_range (independent_fundamentalPoint 3 F)).mono_left
    (tetraEdgePiece_subset_edgeInterior _ _ _ _ _ _ k)

private lemma tetraConfigSet_inter_edgeInterior_piece {F : Type*} [Field F]
    (A12 A13 A14 A23 A24 A34 : Set Fˣ) (k : Fin 6) :
    tetraConfigSet A12 A13 A14 A23 A24 A34 ∩
      edgeInterior (fundamentalPoint 3 F) (edgeEndpoints k).1 (edgeEndpoints k).2 =
        tetraEdgePiece A12 A13 A14 A23 A24 A34 k := by
  rw [tetraConfigSet_eq_range_union_iUnion]
  refine Set.Subset.antisymm (fun x ⟨hxS, hxE⟩ ↦ ?_)
    (Set.subset_inter (fun x hx ↦ Or.inr (Set.mem_iUnion.mpr ⟨k, hx⟩))
      (tetraEdgePiece_subset_edgeInterior _ _ _ _ _ _ k))
  rcases hxS with hr | hxU
  · exact (Set.disjoint_right.mp
      (disjoint_edgeInterior_range (independent_fundamentalPoint 3 F)) hr hxE).elim
  · obtain ⟨k', hk'⟩ := Set.mem_iUnion.mp hxU
    by_cases hkk' : k' = k
    · exact hkk' ▸ hk'
    · exact (Set.disjoint_left.mp
        (disjoint_edgeInterior_distinct_ordered (edgeEndpoints_lt k') (edgeEndpoints_lt k)
          (edgeEndpoints_injective.ne hkk'))
        (tetraEdgePiece_subset_edgeInterior _ _ _ _ _ _ k' hk') hxE).elim

/-- Monotonicity of `tetraConfigSet` in all six edge-parameter sets. -/
theorem tetraConfigSet_mono {F : Type*} [Field F]
    {A12 A13 A14 A23 A24 A34 B12 B13 B14 B23 B24 B34 : Set Fˣ}
    (h12 : A12 ⊆ B12) (h13 : A13 ⊆ B13) (h14 : A14 ⊆ B14)
    (h23 : A23 ⊆ B23) (h24 : A24 ⊆ B24) (h34 : A34 ⊆ B34) :
    tetraConfigSet A12 A13 A14 A23 A24 A34 ⊆ tetraConfigSet B12 B13 B14 B23 B24 B34 := by
  rw [tetraConfigSet_eq_range_union_iUnion, tetraConfigSet_eq_range_union_iUnion]
  refine Set.union_subset_union_right _ (Set.iUnion_mono fun k ↦ ?_)
  fin_cases k <;> exact Set.image_mono ‹_›

/-- Every `tetraConfigSet` is supported on the six edges `simplexEdges (fundamentalPoint 3 F)`. -/
theorem tetraConfigSet_subset_simplexEdges {F : Type*} [Field F]
    (A12 A13 A14 A23 A24 A34 : Set Fˣ) :
    tetraConfigSet A12 A13 A14 A23 A24 A34 ⊆ simplexEdges (fundamentalPoint 3 F) := by
  rw [tetraConfigSet_eq_range_union_iUnion]; rintro x (⟨i, rfl⟩ | hxU)
  · rw [mem_simplexEdges_iff]; fin_cases i
    · exact ⟨0, 1, by decide, Projectivization.mem_joinLine_left _ _⟩
    · exact ⟨1, 0, by decide, Projectivization.mem_joinLine_left _ _⟩
    · exact ⟨2, 0, by decide, Projectivization.mem_joinLine_left _ _⟩
    · exact ⟨3, 0, by decide, Projectivization.mem_joinLine_left _ _⟩
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hxU
    have hkE := tetraEdgePiece_subset_edgeInterior _ _ _ _ _ _ k hk
    exact mem_simplexEdges_iff.mpr ⟨(edgeEndpoints k).1, (edgeEndpoints k).2,
      (edgeEndpoints_lt k).ne, (mem_edgeInterior_iff.mp hkE).1⟩

/-- `simplexEdges (fundamentalPoint 3 F)` equals the full `tetraConfigSet` with `Set.univ` on
every open edge. -/
theorem simplexEdges_fundamentalPoint_three_eq {F : Type*} [Field F] :
    simplexEdges (fundamentalPoint 3 F) =
      tetraConfigSet (F := F) Set.univ Set.univ Set.univ Set.univ Set.univ Set.univ := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (tetraConfigSet_subset_simplexEdges _ _ _ _ _ _)
  obtain ⟨i, j, hij, hxij⟩ := mem_simplexEdges_iff.mp hx
  by_cases hxi : x = fundamentalPoint 3 F i
  · subst hxi; exact fundamentalPoint_mem_tetraConfigSet _ _ _ _ _ _ i
  · by_cases hxj : x = fundamentalPoint 3 F j
    · subst hxj; exact fundamentalPoint_mem_tetraConfigSet _ _ _ _ _ _ j
    · have hmem : x ∈ edgeInterior (fundamentalPoint 3 F) i j :=
        mem_edgeInterior_iff.mpr ⟨hxij, hxi, hxj⟩
      have hpair : ∀ {u v : Fin 4}, u < v → x ∈ edgeInterior (fundamentalPoint 3 F) u v →
          x ∈ tetraConfigSet (F := F) Set.univ Set.univ Set.univ Set.univ Set.univ Set.univ := by
        intro u v huv hxuv
        obtain ⟨k, hk⟩ := exists_edgeEndpoints_of_lt u v huv
        have hu : u = (edgeEndpoints k).1 := by rw [hk]
        have hv : v = (edgeEndpoints k).2 := by rw [hk]
        rw [hu, hv] at hxuv; rw [tetraConfigSet_eq_range_union_iUnion]
        refine Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩)
        fin_cases k
        · obtain ⟨a, rfl⟩ := (range_tetraEdgePoint12 F).symm ▸ hxuv; exact ⟨a, trivial, rfl⟩
        · obtain ⟨b, rfl⟩ := (range_tetraEdgePoint13 F).symm ▸ hxuv; exact ⟨b, trivial, rfl⟩
        · obtain ⟨c, rfl⟩ := (range_tetraEdgePoint14 F).symm ▸ hxuv; exact ⟨c, trivial, rfl⟩
        · obtain ⟨d, rfl⟩ := (range_tetraEdgePoint23 F).symm ▸ hxuv; exact ⟨d, trivial, rfl⟩
        · obtain ⟨e, rfl⟩ := (range_tetraEdgePoint24 F).symm ▸ hxuv; exact ⟨e, trivial, rfl⟩
        · obtain ⟨f, rfl⟩ := (range_tetraEdgePoint34 F).symm ▸ hxuv; exact ⟨f, trivial, rfl⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hpair hlt hmem
      · rw [edgeInterior_comm] at hmem; exact hpair hgt hmem

/-- Number of points of `tetraConfigSet` in `edgeInterior (fundamentalPoint 3 F) 0 1`. -/
theorem ncard_tetraConfigSet_inter_edgeInterior_01 {F : Type*} [Field F]
    (A12 A13 A14 A23 A24 A34 : Set Fˣ) :
    Set.ncard (tetraConfigSet A12 A13 A14 A23 A24 A34 ∩
      edgeInterior (fundamentalPoint 3 F) 0 1) = Set.ncard A12 := by
  change Set.ncard (_ ∩ edgeInterior _ (edgeEndpoints 0).1 (edgeEndpoints 0).2) = _
  rw [tetraConfigSet_inter_edgeInterior_piece, tetraEdgePiece,
    Set.ncard_image_of_injective A12 (injective_tetraEdgePoint12 F)]
/-- Number of points of `tetraConfigSet` in `edgeInterior (fundamentalPoint 3 F) 0 2`. -/
theorem ncard_tetraConfigSet_inter_edgeInterior_02 {F : Type*} [Field F]
    (A12 A13 A14 A23 A24 A34 : Set Fˣ) :
    Set.ncard (tetraConfigSet A12 A13 A14 A23 A24 A34 ∩
      edgeInterior (fundamentalPoint 3 F) 0 2) = Set.ncard A13 := by
  change Set.ncard (_ ∩ edgeInterior _ (edgeEndpoints 1).1 (edgeEndpoints 1).2) = _
  rw [tetraConfigSet_inter_edgeInterior_piece, tetraEdgePiece,
    Set.ncard_image_of_injective A13 (injective_tetraEdgePoint13 F)]
/-- Number of points of `tetraConfigSet` in `edgeInterior (fundamentalPoint 3 F) 0 3`. -/
theorem ncard_tetraConfigSet_inter_edgeInterior_03 {F : Type*} [Field F]
    (A12 A13 A14 A23 A24 A34 : Set Fˣ) :
    Set.ncard (tetraConfigSet A12 A13 A14 A23 A24 A34 ∩
      edgeInterior (fundamentalPoint 3 F) 0 3) = Set.ncard A14 := by
  change Set.ncard (_ ∩ edgeInterior _ (edgeEndpoints 2).1 (edgeEndpoints 2).2) = _
  rw [tetraConfigSet_inter_edgeInterior_piece, tetraEdgePiece,
    Set.ncard_image_of_injective A14 (injective_tetraEdgePoint14 F)]
/-- Number of points of `tetraConfigSet` in `edgeInterior (fundamentalPoint 3 F) 1 2`. -/
theorem ncard_tetraConfigSet_inter_edgeInterior_12 {F : Type*} [Field F]
    (A12 A13 A14 A23 A24 A34 : Set Fˣ) :
    Set.ncard (tetraConfigSet A12 A13 A14 A23 A24 A34 ∩
      edgeInterior (fundamentalPoint 3 F) 1 2) = Set.ncard A23 := by
  change Set.ncard (_ ∩ edgeInterior _ (edgeEndpoints 3).1 (edgeEndpoints 3).2) = _
  rw [tetraConfigSet_inter_edgeInterior_piece, tetraEdgePiece,
    Set.ncard_image_of_injective A23 (injective_tetraEdgePoint23 F)]
/-- Number of points of `tetraConfigSet` in `edgeInterior (fundamentalPoint 3 F) 1 3`. -/
theorem ncard_tetraConfigSet_inter_edgeInterior_13 {F : Type*} [Field F]
    (A12 A13 A14 A23 A24 A34 : Set Fˣ) :
    Set.ncard (tetraConfigSet A12 A13 A14 A23 A24 A34 ∩
      edgeInterior (fundamentalPoint 3 F) 1 3) = Set.ncard A24 := by
  change Set.ncard (_ ∩ edgeInterior _ (edgeEndpoints 4).1 (edgeEndpoints 4).2) = _
  rw [tetraConfigSet_inter_edgeInterior_piece, tetraEdgePiece,
    Set.ncard_image_of_injective A24 (injective_tetraEdgePoint24 F)]
/-- Number of points of `tetraConfigSet` in `edgeInterior (fundamentalPoint 3 F) 2 3`. -/
theorem ncard_tetraConfigSet_inter_edgeInterior_23 {F : Type*} [Field F]
    (A12 A13 A14 A23 A24 A34 : Set Fˣ) :
    Set.ncard (tetraConfigSet A12 A13 A14 A23 A24 A34 ∩
      edgeInterior (fundamentalPoint 3 F) 2 3) = Set.ncard A34 := by
  change Set.ncard (_ ∩ edgeInterior _ (edgeEndpoints 5).1 (edgeEndpoints 5).2) = _
  rw [tetraConfigSet_inter_edgeInterior_piece, tetraEdgePiece,
    Set.ncard_image_of_injective A34 (injective_tetraEdgePoint34 F)]

private lemma ncard_tetraConfigSet_inter_edgeInterior_eq {F : Type*} [Field F] {a : ℕ}
    {A12 A13 A14 A23 A24 A34 : Set Fˣ}
    (h12 : Set.ncard A12 = a) (h13 : Set.ncard A13 = a) (h14 : Set.ncard A14 = a)
    (h23 : Set.ncard A23 = a) (h24 : Set.ncard A24 = a) (h34 : Set.ncard A34 = a)
    {i j : Fin 4} (hij : i ≠ j) :
    Set.ncard (tetraConfigSet A12 A13 A14 A23 A24 A34 ∩
      edgeInterior (fundamentalPoint 3 F) i j) = a := by
  have hlt : ∀ {u v : Fin 4}, u < v →
      Set.ncard (tetraConfigSet A12 A13 A14 A23 A24 A34 ∩
        edgeInterior (fundamentalPoint 3 F) u v) = a := by
    intro u v huv
    obtain ⟨k, hk⟩ := exists_edgeEndpoints_of_lt u v huv
    have hu : u = (edgeEndpoints k).1 := by rw [hk]
    have hv : v = (edgeEndpoints k).2 := by rw [hk]
    rw [hu, hv, tetraConfigSet_inter_edgeInterior_piece]; fin_cases k
    · exact (Set.ncard_image_of_injective A12 (injective_tetraEdgePoint12 F)).trans h12
    · exact (Set.ncard_image_of_injective A13 (injective_tetraEdgePoint13 F)).trans h13
    · exact (Set.ncard_image_of_injective A14 (injective_tetraEdgePoint14 F)).trans h14
    · exact (Set.ncard_image_of_injective A23 (injective_tetraEdgePoint23 F)).trans h23
    · exact (Set.ncard_image_of_injective A24 (injective_tetraEdgePoint24 F)).trans h24
    · exact (Set.ncard_image_of_injective A34 (injective_tetraEdgePoint34 F)).trans h34
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · rw [edgeInterior_comm]; exact hlt h

/-- Over a finite field $F$, the cardinality of `tetraConfigSet` equals $4$ plus the sum of the
cardinalities of its six open-edge parameter sets. -/
theorem ncard_tetraConfigSet {F : Type*} [Field F] [Finite F]
    (A12 A13 A14 A23 A24 A34 : Set Fˣ) :
    Set.ncard (tetraConfigSet A12 A13 A14 A23 A24 A34) =
      4 + Set.ncard A12 + Set.ncard A13 + Set.ncard A14 +
        Set.ncard A23 + Set.ncard A24 + Set.ncard A34 := by
  classical
  have : Finite (Fin 4 → F) := Pi.finite
  let P := tetraEdgePiece A12 A13 A14 A23 A24 A34
  have hdisj_range : Disjoint (Set.range (fundamentalPoint 3 F)) (⋃ k : Fin 6, P k) :=
    Set.disjoint_iUnion_right.mpr fun k ↦
      (disjoint_tetraEdgePiece_range A12 A13 A14 A23 A24 A34 k).symm
  have hnc_biU : ∀ s : Finset (Fin 6),
      Set.ncard (⋃ k ∈ s, P k) = ∑ k ∈ s, Set.ncard (P k) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert k s' hks ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hks]
      have hdisj_ks : Disjoint (P k) (⋃ j ∈ s', P j) :=
        Set.disjoint_iUnion₂_right.mpr fun j hj ↦
          disjoint_tetraEdgePiece_of_ne A12 A13 A14 A23 A24 A34 (fun h ↦ hks (h ▸ hj))
      rw [Set.ncard_union_eq hdisj_ks (Set.toFinite _)
        (s'.finite_toSet.biUnion fun _ _ ↦ Set.toFinite _), ih]
  have hU : (⋃ k : Fin 6, P k) = ⋃ k ∈ (Finset.univ : Finset (Fin 6)), P k := by ext; simp
  rw [tetraConfigSet_eq_range_union_iUnion,
    Set.ncard_union_eq hdisj_range (Set.toFinite _) (Set.toFinite _),
    Set.ncard_range_of_injective (injective_fundamentalPoint 3 F), Nat.card_fin, hU,
    hnc_biU Finset.univ, Fin.sum_univ_six]
  simp only [P, tetraEdgePiece,
    Set.ncard_image_of_injective A12 (injective_tetraEdgePoint12 F),
    Set.ncard_image_of_injective A13 (injective_tetraEdgePoint13 F),
    Set.ncard_image_of_injective A14 (injective_tetraEdgePoint14 F),
    Set.ncard_image_of_injective A23 (injective_tetraEdgePoint23 F),
    Set.ncard_image_of_injective A24 (injective_tetraEdgePoint24 F),
    Set.ncard_image_of_injective A34 (injective_tetraEdgePoint34 F)]
  omega

end TetrahedralEdgeParametrizations

/-! ### Incidence of General Lines and Hyperplanes with Tetrahedral Edges -/

section IncidenceEngine

private lemma subsingleton_generalLine_inter_joinLine {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] {P : ι → Projectivization F V} {L : Projectivization.Subspace F V}
    (hL : IsGeneralLine P L) {i j : ι} (hpq : P i ≠ P j) :
    ((L : Set (Projectivization F V)) ∩ Projectivization.joinLine (P i) (P j)).Subsingleton := by
  intro x hx y hy; by_contra hxy
  have hxyL := Projectivization.joinLine_le_iff.mpr ⟨hx.1, hy.1⟩
  have hxyE := Projectivization.joinLine_le_iff.mpr ⟨hx.2, hy.2⟩
  have heq : Projectivization.joinLine x y = Projectivization.joinLine (P i) (P j) :=
    Projectivization.Subspace.submodule.injective <|
      Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hxyE)
        ((Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hxy).trans
          (Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hpq).symm)
  exact (isGeneralLine_iff.mp hL).2 i ((heq ▸ hxyL) (Projectivization.mem_joinLine_left _ _))

private lemma finite_generalLine_inter_simplexEdges {F : Type*} [Field F]
    {L : Projectivization.Subspace F (Fin 4 → F)} (hL : IsGeneralLine (fundamentalPoint 3 F) L) :
    ((L : Set (PG 3 F)) ∩ simplexEdges (fundamentalPoint 3 F)).Finite := by
  rw [simplexEdges_def, Set.inter_iUnion]; refine Set.finite_iUnion fun i ↦ ?_
  rw [Set.inter_iUnion]; refine Set.finite_iUnion fun j ↦ ?_; rw [Set.inter_iUnion]
  exact Set.finite_iUnion fun hij ↦
    (subsingleton_generalLine_inter_joinLine hL ((injective_fundamentalPoint 3 F).ne hij)).finite

private lemma exists_mk_comb_of_three_mem_line {F : Type*} [Field F]
    {L : Projectivization.Subspace F (Fin 4 → F)} (hL : IsProjectiveLine L)
    {vx vy vz : Fin 4 → F} {hvx : vx ≠ 0} {hvy : vy ≠ 0} {hvz : vz ≠ 0}
    (hxL : Projectivization.mk F vx hvx ∈ L) (hyL : Projectivization.mk F vy hvy ∈ L)
    (hzL : Projectivization.mk F vz hvz ∈ L)
    (hxy : Projectivization.mk F vx hvx ≠ Projectivization.mk F vy hvy) :
    ∃ α β : F, α • vx + β • vy = vz := by
  have hdimL : Module.finrank F L.submodule = 2 := isProjectiveLine_iff.mp hL
  have : FiniteDimensional F L.submodule := Module.finite_of_finrank_pos (by omega)
  have hle := Projectivization.joinLine_le_iff.mpr ⟨hxL, hyL⟩
  have hdim_xy := Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hxy
  have heq : Projectivization.joinLine (Projectivization.mk F vx hvx)
      (Projectivization.mk F vy hvy) = L :=
    Projectivization.Subspace.submodule.injective <|
      Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hle)
        (hdim_xy.trans hdimL.symm)
  have hzJ : Projectivization.mk F vz hvz ∈
      Projectivization.joinLine (Projectivization.mk F vx hvx) (Projectivization.mk F vy hvy) :=
    heq.symm ▸ hzL
  have hmem : vz ∈ (F ∙ vx) ⊔ (F ∙ vy) := by
    simpa only [Projectivization.submodule_joinLine, Projectivization.submodule_mk] using
      (Projectivization.Subspace.mem_submodule_iff _ hvz).mpr hzJ
  obtain ⟨_, hu, _, hv, rfl⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨α, β, rfl⟩

private def edgeSupp (k : Fin 6) : Finset (Fin 4) := {(edgeEndpoints k).1, (edgeEndpoints k).2}

private lemma pointSupport_eq_edgeSupp_of_mem_piece {F : Type*} [Field F]
    {A12 A13 A14 A23 A24 A34 : Set Fˣ} {k : Fin 6} {x : PG 3 F}
    (hx : x ∈ tetraEdgePiece A12 A13 A14 A23 A24 A34 k) : pointSupport x = edgeSupp k := by
  fin_cases k
  · obtain ⟨a, _, rfl⟩ := hx; rw [tetraEdgePoint12_eq_std]; exact pointSupport_stdEdgePoint _ (-a)
  · obtain ⟨b, _, rfl⟩ := hx; rw [tetraEdgePoint13_eq_std]; exact pointSupport_stdEdgePoint _ b
  · obtain ⟨c, _, rfl⟩ := hx; rw [tetraEdgePoint14_eq_std]; exact pointSupport_stdEdgePoint _ c
  · obtain ⟨d, _, rfl⟩ := hx; rw [tetraEdgePoint23_eq_std]; exact pointSupport_stdEdgePoint _ d
  · obtain ⟨e, _, rfl⟩ := hx; rw [tetraEdgePoint24_eq_std]; exact pointSupport_stdEdgePoint _ e
  · obtain ⟨f, _, rfl⟩ := hx; rw [tetraEdgePoint34_eq_std]; exact pointSupport_stdEdgePoint _ (-f)

private lemma tri_edge_dichotomy (i₀ i₁ i₂ : Fin 6) (h01 : i₀ < i₁) (h12 : i₁ < i₂) :
    (i₀ = 0 ∧ i₁ = 1 ∧ i₂ = 3) ∨ (i₀ = 0 ∧ i₁ = 2 ∧ i₂ = 4) ∨
    (i₀ = 1 ∧ i₁ = 2 ∧ i₂ = 5) ∨ (i₀ = 3 ∧ i₁ = 4 ∧ i₂ = 5) ∨
    ∃ m : Fin 4,
      (m ∈ edgeSupp i₀ ∧ m ∉ edgeSupp i₁ ∧ m ∉ edgeSupp i₂) ∨
      (m ∉ edgeSupp i₀ ∧ m ∈ edgeSupp i₁ ∧ m ∉ edgeSupp i₂) ∨
      (m ∉ edgeSupp i₀ ∧ m ∉ edgeSupp i₁ ∧ m ∈ edgeSupp i₂) := by
  fin_cases i₀ <;> fin_cases i₁
  all_goals try exact absurd h01 (by decide)
  all_goals fin_cases i₂; all_goals try exact absurd h12 (by decide)
  all_goals simp only [edgeSupp, edgeEndpoints, Finset.mem_insert, Finset.mem_singleton]; decide

private lemma subsingleton_generalLine_inter_tetraEdgePiece {F : Type*} [Field F]
    {L : Projectivization.Subspace F (Fin 4 → F)} (hL : IsGeneralLine (fundamentalPoint 3 F) L)
    (A12 A13 A14 A23 A24 A34 : Set Fˣ) (k : Fin 6) :
    ((L : Set (PG 3 F)) ∩ tetraEdgePiece A12 A13 A14 A23 A24 A34 k).Subsingleton :=
  (subsingleton_generalLine_inter_joinLine hL
    ((injective_fundamentalPoint 3 F).ne (edgeEndpoints_lt k).ne)).anti
    (Set.inter_subset_inter_right _ ((tetraEdgePiece_subset_edgeInterior _ _ _ _ _ _ k).trans
      fun _ hx ↦ (mem_edgeInterior_iff.mp hx).1))
private lemma unit_mul_of_comb_neg_left {F : Type*} [Field F] {α β : F} {u v w : Fˣ}
    (h0 : α + β = 0) (h1 : -(α * (u : F)) = 1) (h2 : β * (v : F) = (w : F)) : u * w = v := by
  have hβ : β = -α := eq_neg_of_add_eq_zero_right h0; ext; push_cast
  calc (u : F) * (w : F) = (u : F) * (β * (v : F)) := by rw [h2]
    _ = (-(α * (u : F))) * (v : F) := by rw [hβ]; ring
    _ = (v : F) := by rw [h1, one_mul]
private lemma unit_mul_of_comb_neg_right {F : Type*} [Field F] {α β : F} {u v w : Fˣ}
    (h0 : α + β = 0) (h1 : α * (u : F) = 1) (h2 : β * (v : F) = -(w : F)) : u * w = v := by
  have hβ : β = -α := eq_neg_of_add_eq_zero_right h0; ext; push_cast
  calc (u : F) * (w : F) = (u : F) * (-(β * (v : F))) := by rw [h2, neg_neg]
    _ = (α * (u : F)) * (v : F) := by rw [hβ]; ring
    _ = (v : F) := by rw [h1, one_mul]

private lemma face_relation_of_ncard_gt_two_on_generalLine {F : Type*} [Field F]
    {A12 A13 A14 A23 A24 A34 : Set Fˣ} {S : Set (PG 3 F)}
    (hS : S ⊆ tetraConfigSet A12 A13 A14 A23 A24 A34)
    {L : Projectivization.Subspace F (Fin 4 → F)} (hL : IsGeneralLine (fundamentalPoint 3 F) L)
    (hgt : 2 < Set.ncard ((L : Set (PG 3 F)) ∩ S)) :
    (∃ a ∈ A12, ∃ b ∈ A13, ∃ d ∈ A23, tetraEdgePoint12 a ∈ (L : Set (PG 3 F)) ∩ S ∧
      tetraEdgePoint13 b ∈ (L : Set (PG 3 F)) ∩ S ∧
      tetraEdgePoint23 d ∈ (L : Set (PG 3 F)) ∩ S ∧ a * d = b) ∨
    (∃ a ∈ A12, ∃ c ∈ A14, ∃ e ∈ A24, tetraEdgePoint12 a ∈ (L : Set (PG 3 F)) ∩ S ∧
      tetraEdgePoint14 c ∈ (L : Set (PG 3 F)) ∩ S ∧
      tetraEdgePoint24 e ∈ (L : Set (PG 3 F)) ∩ S ∧ a * e = c) ∨
    (∃ b ∈ A13, ∃ c ∈ A14, ∃ f ∈ A34, tetraEdgePoint13 b ∈ (L : Set (PG 3 F)) ∩ S ∧
      tetraEdgePoint14 c ∈ (L : Set (PG 3 F)) ∩ S ∧
      tetraEdgePoint34 f ∈ (L : Set (PG 3 F)) ∩ S ∧ b * f = c) ∨
    (∃ d ∈ A23, ∃ e ∈ A24, ∃ f ∈ A34, tetraEdgePoint23 d ∈ (L : Set (PG 3 F)) ∩ S ∧
      tetraEdgePoint24 e ∈ (L : Set (PG 3 F)) ∩ S ∧
      tetraEdgePoint34 f ∈ (L : Set (PG 3 F)) ∩ S ∧ d * f = e) := by
  classical
  have hfin : ((L : Set (PG 3 F)) ∩ S).Finite :=
    (finite_generalLine_inter_simplexEdges hL).subset
      (Set.inter_subset_inter_right _ (hS.trans (tetraConfigSet_subset_simplexEdges _ _ _ _ _ _)))
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset] at hgt
  obtain ⟨x₀, hx₀T, x₁, hx₁T, x₂, hx₂T, hx01, hx02, hx12⟩ := Finset.two_lt_card.mp hgt
  have hx₀ := hfin.mem_toFinset.mp hx₀T; have hx₁ := hfin.mem_toFinset.mp hx₁T
  have hx₂ := hfin.mem_toFinset.mp hx₂T
  have hex_piece : ∀ {x : PG 3 F}, x ∈ (L : Set (PG 3 F)) ∩ S →
      ∃ k : Fin 6, x ∈ tetraEdgePiece A12 A13 A14 A23 A24 A34 k := fun {x} hx ↦ by
    have hxC := hS hx.2; rw [tetraConfigSet_eq_range_union_iUnion] at hxC
    rcases hxC with ⟨i, rfl⟩ | hxU
    · exact ((isGeneralLine_iff.mp hL).2 i hx.1).elim
    · exact Set.mem_iUnion.mp hxU
  obtain ⟨k₀, hk₀⟩ := hex_piece hx₀; obtain ⟨k₁, hk₁⟩ := hex_piece hx₁
  obtain ⟨k₂, hk₂⟩ := hex_piece hx₂
  have hk01 : k₀ ≠ k₁ := fun h ↦ hx01 <|
    subsingleton_generalLine_inter_tetraEdgePiece hL _ _ _ _ _ _ k₀ ⟨hx₀.1, hk₀⟩ ⟨hx₁.1, h ▸ hk₁⟩
  have hk02 : k₀ ≠ k₂ := fun h ↦ hx02 <|
    subsingleton_generalLine_inter_tetraEdgePiece hL _ _ _ _ _ _ k₀ ⟨hx₀.1, hk₀⟩ ⟨hx₂.1, h ▸ hk₂⟩
  have hk12 : k₁ ≠ k₂ := fun h ↦ hx12 <|
    subsingleton_generalLine_inter_tetraEdgePiece hL _ _ _ _ _ _ k₁ ⟨hx₁.1, hk₁⟩ ⟨hx₂.1, h ▸ hk₂⟩
  let Ks : Finset (Fin 6) := {k₀, k₁, k₂}
  have hKs_card : Ks.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hk01, hk02]),
      Finset.card_insert_of_notMem (by simp [hk12]), Finset.card_singleton]
  let emb : Fin 3 ↪o Fin 6 := Ks.orderEmbOfFin hKs_card
  have hmem_emb : ∀ r : Fin 3, ∃ y ∈ (L : Set (PG 3 F)) ∩ S,
      y ∈ tetraEdgePiece A12 A13 A14 A23 A24 A34 (emb r) := fun r ↦ by
    have hr : emb r ∈ Ks := Ks.orderEmbOfFin_mem hKs_card r
    simp only [Ks, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with heq | heq | heq
    · exact ⟨x₀, hx₀, heq ▸ hk₀⟩
    · exact ⟨x₁, hx₁, heq ▸ hk₁⟩
    · exact ⟨x₂, hx₂, heq ▸ hk₂⟩
  obtain ⟨y₀, hy₀LS, hy₀P⟩ := hmem_emb 0; obtain ⟨y₁, hy₁LS, hy₁P⟩ := hmem_emb 1
  obtain ⟨y₂, hy₂LS, hy₂P⟩ := hmem_emb 2
  have hi01 : emb 0 < emb 1 := emb.strictMono (by decide)
  have hi12 : emb 1 < emb 2 := emb.strictMono (by decide)
  have hy01 : y₀ ≠ y₁ :=
    Set.disjoint_iff_forall_ne.mp (disjoint_tetraEdgePiece_of_ne _ _ _ _ _ _ hi01.ne) hy₀P hy₁P
  have hy02 : y₀ ≠ y₂ :=
    Set.disjoint_iff_forall_ne.mp
      (disjoint_tetraEdgePiece_of_ne _ _ _ _ _ _ (hi01.trans hi12).ne) hy₀P hy₂P
  have hy12 : y₁ ≠ y₂ :=
    Set.disjoint_iff_forall_ne.mp (disjoint_tetraEdgePiece_of_ne _ _ _ _ _ _ hi12.ne) hy₁P hy₂P
  have hL_line : IsProjectiveLine L := (isGeneralLine_iff.mp hL).1
  rcases tri_edge_dichotomy (emb 0) (emb 1) (emb 2) hi01 hi12 with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨m, hm⟩
  · rw [h0] at hy₀P; rw [h1] at hy₁P; rw [h2] at hy₂P
    obtain ⟨a, haA, rfl⟩ := hy₀P; obtain ⟨b, hbA, rfl⟩ := hy₁P; obtain ⟨d, hdA, rfl⟩ := hy₂P
    have hx := SetLike.mem_coe.mp hy₀LS.1; have hy := SetLike.mem_coe.mp hy₁LS.1
    have hz := SetLike.mem_coe.mp hy₂LS.1
    rw [tetraEdgePoint12_def] at hx hy01; rw [tetraEdgePoint13_def] at hy hy01
    rw [tetraEdgePoint23_def] at hz
    obtain ⟨α, β, hαβ⟩ := exists_mk_comb_of_three_mem_line hL_line hx hy hz hy01
    exact Or.inl ⟨a, haA, b, hbA, d, hdA, hy₀LS, hy₁LS, hy₂LS,
      unit_mul_of_comb_neg_left (by simpa using congr_fun hαβ 0)
        (by simpa using congr_fun hαβ 1) (by simpa using congr_fun hαβ 2)⟩
  · rw [h0] at hy₀P; rw [h1] at hy₁P; rw [h2] at hy₂P
    obtain ⟨a, haA, rfl⟩ := hy₀P; obtain ⟨c, hcA, rfl⟩ := hy₁P; obtain ⟨e, heA, rfl⟩ := hy₂P
    have hx := SetLike.mem_coe.mp hy₀LS.1; have hy := SetLike.mem_coe.mp hy₁LS.1
    have hz := SetLike.mem_coe.mp hy₂LS.1
    rw [tetraEdgePoint12_def] at hx hy01; rw [tetraEdgePoint14_def] at hy hy01
    rw [tetraEdgePoint24_def] at hz
    obtain ⟨α, β, hαβ⟩ := exists_mk_comb_of_three_mem_line hL_line hx hy hz hy01
    exact Or.inr <| Or.inl ⟨a, haA, c, hcA, e, heA, hy₀LS, hy₁LS, hy₂LS,
      unit_mul_of_comb_neg_left (by simpa using congr_fun hαβ 0)
        (by simpa using congr_fun hαβ 1) (by simpa using congr_fun hαβ 3)⟩
  · rw [h0] at hy₀P; rw [h1] at hy₁P; rw [h2] at hy₂P
    obtain ⟨b, hbA, rfl⟩ := hy₀P; obtain ⟨c, hcA, rfl⟩ := hy₁P; obtain ⟨f, hfA, rfl⟩ := hy₂P
    have hx := SetLike.mem_coe.mp hy₀LS.1; have hy := SetLike.mem_coe.mp hy₁LS.1
    have hz := SetLike.mem_coe.mp hy₂LS.1
    rw [tetraEdgePoint13_def] at hx hy01; rw [tetraEdgePoint14_def] at hy hy01
    rw [tetraEdgePoint34_def] at hz
    obtain ⟨α, β, hαβ⟩ := exists_mk_comb_of_three_mem_line hL_line hx hy hz hy01
    exact Or.inr <| Or.inr <| Or.inl ⟨b, hbA, c, hcA, f, hfA, hy₀LS, hy₁LS, hy₂LS,
      unit_mul_of_comb_neg_right (by simpa using congr_fun hαβ 0)
        (by simpa using congr_fun hαβ 2) (by simpa using congr_fun hαβ 3)⟩
  · rw [h0] at hy₀P; rw [h1] at hy₁P; rw [h2] at hy₂P
    obtain ⟨d, hdA, rfl⟩ := hy₀P; obtain ⟨e, heA, rfl⟩ := hy₁P; obtain ⟨f, hfA, rfl⟩ := hy₂P
    have hx := SetLike.mem_coe.mp hy₀LS.1; have hy := SetLike.mem_coe.mp hy₁LS.1
    have hz := SetLike.mem_coe.mp hy₂LS.1
    rw [tetraEdgePoint23_def] at hx hy01; rw [tetraEdgePoint24_def] at hy hy01
    rw [tetraEdgePoint34_def] at hz
    obtain ⟨α, β, hαβ⟩ := exists_mk_comb_of_three_mem_line hL_line hx hy hz hy01
    exact Or.inr <| Or.inr <| Or.inr ⟨d, hdA, e, heA, f, hfA, hy₀LS, hy₁LS, hy₂LS,
      unit_mul_of_comb_neg_right (by simpa using congr_fun hαβ 1)
        (by simpa using congr_fun hαβ 2) (by simpa using congr_fun hαβ 3)⟩
  · obtain ⟨α, β, hrep⟩ := exists_mk_comb_of_three_mem_line hL_line
      (y₀.mk_rep.symm ▸ hy₀LS.1) (y₁.mk_rep.symm ▸ hy₁LS.1) (y₂.mk_rep.symm ▸ hy₂LS.1)
      (by rwa [y₀.mk_rep, y₁.mk_rep])
    have hα : α ≠ 0 := fun h ↦ by
      rw [h, zero_smul, zero_add] at hrep
      exact hy12.symm (by
        rw [← y₂.mk_rep, ← y₁.mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨β, hrep⟩)
    have hβ : β ≠ 0 := fun h ↦ by
      rw [h, zero_smul, add_zero] at hrep
      exact hy02.symm (by
        rw [← y₂.mk_rep, ← y₀.mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨α, hrep⟩)
    have hm_eq : α * y₀.rep m + β * y₁.rep m = y₂.rep m := congr_fun hrep m
    have hs0 : m ∈ edgeSupp (emb 0) ↔ y₀.rep m ≠ 0 := by
      rw [← pointSupport_eq_edgeSupp_of_mem_piece hy₀P, mem_pointSupport_iff]
    have hs1 : m ∈ edgeSupp (emb 1) ↔ y₁.rep m ≠ 0 := by
      rw [← pointSupport_eq_edgeSupp_of_mem_piece hy₁P, mem_pointSupport_iff]
    have hs2 : m ∈ edgeSupp (emb 2) ↔ y₂.rep m ≠ 0 := by
      rw [← pointSupport_eq_edgeSupp_of_mem_piece hy₂P, mem_pointSupport_iff]
    rcases hm with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · rw [not_not.mp (hs1.not.mp h1), not_not.mp (hs2.not.mp h2), mul_zero, add_zero] at hm_eq
      exact (mul_ne_zero hα (hs0.mp h0) hm_eq).elim
    · rw [not_not.mp (hs0.not.mp h0), not_not.mp (hs2.not.mp h2), mul_zero, zero_add] at hm_eq
      exact (mul_ne_zero hβ (hs1.mp h1) hm_eq).elim
    · rw [not_not.mp (hs0.not.mp h0), not_not.mp (hs1.not.mp h1), mul_zero, mul_zero,
        add_zero] at hm_eq
      exact (hs2.mp h2 hm_eq.symm).elim

private lemma isWeakCap_tetraConfigSet_of_no_face_mul {F : Type*} [Field F]
    {A12 A13 A14 A23 A24 A34 : Set Fˣ}
    (h123 : ∀ a ∈ A12, ∀ b ∈ A13, ∀ d ∈ A23, a * d ≠ b)
    (h124 : ∀ a ∈ A12, ∀ c ∈ A14, ∀ e ∈ A24, a * e ≠ c)
    (h134 : ∀ b ∈ A13, ∀ c ∈ A14, ∀ f ∈ A34, b * f ≠ c)
    (h234 : ∀ d ∈ A23, ∀ e ∈ A24, ∀ f ∈ A34, d * f ≠ e) :
    IsWeakCap (fundamentalPoint 3 F) (tetraConfigSet A12 A13 A14 A23 A24 A34) := by
  rw [isWeakCap_iff]; intro L hL
  refine ⟨(finite_generalLine_inter_simplexEdges hL).subset
    (Set.inter_subset_inter_right _ (tetraConfigSet_subset_simplexEdges _ _ _ _ _ _)), ?_⟩
  by_contra hgt
  rcases face_relation_of_ncard_gt_two_on_generalLine Set.Subset.rfl hL
      (Nat.lt_of_not_ge hgt) with
    ⟨a, ha, b, hb, d, hd, _, _, _, heq⟩ | ⟨a, ha, c, hc, e, he, _, _, _, heq⟩ |
    ⟨b, hb, c, hc, f, hf, _, _, _, heq⟩ | ⟨d, hd, e, he, f, hf, _, _, _, heq⟩
  · exact h123 a ha b hb d hd heq
  · exact h124 a ha c hc e he heq
  · exact h134 b hb c hc f hf heq
  · exact h234 d hd e he f hf heq

private lemma unit_eq_inv_mul_iff {F : Type*} [Field F] {x u v : Fˣ} :
    (u : F) - (v : F) * (x : F) = 0 ↔ x = v⁻¹ * u := by
  refine ⟨fun h ↦ Units.ext ?_, fun h ↦ ?_⟩
  · push_cast; have hvx : (v : F) * (x : F) = (u : F) := (sub_eq_zero.mp h).symm
    rw [← hvx, ← mul_assoc, inv_mul_cancel₀ v.ne_zero, one_mul]
  · have hv := congr_arg Units.val h; push_cast at hv
    rw [hv, ← mul_assoc, mul_inv_cancel₀ v.ne_zero, one_mul, sub_self]

private lemma unit_eq_neg_inv_mul_iff {F : Type*} [Field F] {x u v : Fˣ} :
    (u : F) + (v : F) * (x : F) = 0 ↔ x = -(v⁻¹ * u) := by
  refine ⟨fun h ↦ Units.ext ?_, fun h ↦ ?_⟩
  · push_cast; have hvx : (v : F) * (x : F) = -(u : F) := eq_neg_of_add_eq_zero_right h
    rw [← mul_neg, ← hvx, ← mul_assoc, inv_mul_cancel₀ v.ne_zero, one_mul]
  · have hv := congr_arg Units.val h; push_cast at hv
    rw [hv, mul_neg, ← mul_assoc, mul_inv_cancel₀ v.ne_zero, one_mul, add_neg_cancel]

private lemma tetraEdgePoint12_mem_coordHyperplane_iff {F : Type*} [Field F]
    (u : Fin 4 → Fˣ) (a : Fˣ) :
    tetraEdgePoint12 a ∈ coordHyperplane (fun i ↦ (u i : F)) ↔ a = (u 1)⁻¹ * u 0 := by
  rw [tetraEdgePoint12_def, mem_coordHyperplane_mk_iff, ← unit_eq_inv_mul_iff]
  exact iff_of_eq (congr_arg (· = (0 : F)) (by rw [Fin.sum_univ_four]; simp; ring))
private lemma tetraEdgePoint13_mem_coordHyperplane_iff {F : Type*} [Field F]
    (u : Fin 4 → Fˣ) (b : Fˣ) :
    tetraEdgePoint13 b ∈ coordHyperplane (fun i ↦ (u i : F)) ↔ b = -((u 2)⁻¹ * u 0) := by
  rw [tetraEdgePoint13_def, mem_coordHyperplane_mk_iff, ← unit_eq_neg_inv_mul_iff]
  exact iff_of_eq (congr_arg (· = (0 : F)) (by rw [Fin.sum_univ_four]; simp))
private lemma tetraEdgePoint14_mem_coordHyperplane_iff {F : Type*} [Field F]
    (u : Fin 4 → Fˣ) (c : Fˣ) :
    tetraEdgePoint14 c ∈ coordHyperplane (fun i ↦ (u i : F)) ↔ c = -((u 3)⁻¹ * u 0) := by
  rw [tetraEdgePoint14_def, mem_coordHyperplane_mk_iff, ← unit_eq_neg_inv_mul_iff]
  exact iff_of_eq (congr_arg (· = (0 : F)) (by rw [Fin.sum_univ_four]; simp))
private lemma tetraEdgePoint23_mem_coordHyperplane_iff {F : Type*} [Field F]
    (u : Fin 4 → Fˣ) (d : Fˣ) :
    tetraEdgePoint23 d ∈ coordHyperplane (fun i ↦ (u i : F)) ↔ d = -((u 2)⁻¹ * u 1) := by
  rw [tetraEdgePoint23_def, mem_coordHyperplane_mk_iff, ← unit_eq_neg_inv_mul_iff]
  exact iff_of_eq (congr_arg (· = (0 : F)) (by rw [Fin.sum_univ_four]; simp))
private lemma tetraEdgePoint24_mem_coordHyperplane_iff {F : Type*} [Field F]
    (u : Fin 4 → Fˣ) (e : Fˣ) :
    tetraEdgePoint24 e ∈ coordHyperplane (fun i ↦ (u i : F)) ↔ e = -((u 3)⁻¹ * u 1) := by
  rw [tetraEdgePoint24_def, mem_coordHyperplane_mk_iff, ← unit_eq_neg_inv_mul_iff]
  exact iff_of_eq (congr_arg (· = (0 : F)) (by rw [Fin.sum_univ_four]; simp))
private lemma tetraEdgePoint34_mem_coordHyperplane_iff {F : Type*} [Field F]
    (u : Fin 4 → Fˣ) (f : Fˣ) :
    tetraEdgePoint34 f ∈ coordHyperplane (fun i ↦ (u i : F)) ↔ f = (u 3)⁻¹ * u 2 := by
  rw [tetraEdgePoint34_def, mem_coordHyperplane_mk_iff, ← unit_eq_inv_mul_iff]
  exact iff_of_eq (congr_arg (· = (0 : F)) (by rw [Fin.sum_univ_four]; simp; ring))

private lemma finite_coordHyperplane_inter_simplexEdges {F : Type*} [Field F] (u : Fin 4 → Fˣ) :
    ((coordHyperplane (fun i ↦ (u i : F)) : Set (PG 3 F)) ∩
      simplexEdges (fundamentalPoint 3 F)).Finite := by
  let T : Set (PG 3 F) :=
    {tetraEdgePoint12 ((u 1)⁻¹ * u 0), tetraEdgePoint13 (-((u 2)⁻¹ * u 0)),
     tetraEdgePoint14 (-((u 3)⁻¹ * u 0)), tetraEdgePoint23 (-((u 2)⁻¹ * u 1)),
     tetraEdgePoint24 (-((u 3)⁻¹ * u 1)), tetraEdgePoint34 ((u 3)⁻¹ * u 2)}
  refine T.toFinite.subset fun x ⟨hxH, hxE⟩ ↦ ?_
  rw [simplexEdges_fundamentalPoint_three_eq] at hxE
  simp only [tetraConfigSet_def, Set.mem_union] at hxE
  rcases hxE with ((((((⟨i, rfl⟩ | ⟨a, _, rfl⟩) | ⟨b, _, rfl⟩) | ⟨c, _, rfl⟩) |
      ⟨d, _, rfl⟩) | ⟨e, _, rfl⟩) | ⟨f, _, rfl⟩)
  · exact ((u i).ne_zero ((fundamentalPoint_mem_coordHyperplane_iff i).mp hxH)).elim
  · rw [(tetraEdgePoint12_mem_coordHyperplane_iff u a).mp hxH]; simp [T]
  · rw [(tetraEdgePoint13_mem_coordHyperplane_iff u b).mp hxH]; simp [T]
  · rw [(tetraEdgePoint14_mem_coordHyperplane_iff u c).mp hxH]; simp [T]
  · rw [(tetraEdgePoint23_mem_coordHyperplane_iff u d).mp hxH]; simp [T]
  · rw [(tetraEdgePoint24_mem_coordHyperplane_iff u e).mp hxH]; simp [T]
  · rw [(tetraEdgePoint34_mem_coordHyperplane_iff u f).mp hxH]; simp [T]

end IncidenceEngine

/-! ### Tetrahedral Subgroup Weak Caps and Nonsquare Weak Caps -/

section WeakCapConstruction

/-- Tetrahedral weak cap in $\mathrm{PG}(3, F)$ associated with a multiplicative subgroup
$H \le F^\times$, assigning $H$ to edges $P_0P_1, P_0P_3, P_1P_2, P_2P_3$ and $F^\times \setminus H$
to edges $P_0P_2, P_1P_3$. -/
@[expose] def tetraWeakCap {F : Type*} [Field F] (H : Subgroup Fˣ) : Set (PG 3 F) :=
  tetraConfigSet (H : Set Fˣ) (H : Set Fˣ)ᶜ (H : Set Fˣ) (H : Set Fˣ) (H : Set Fˣ)ᶜ (H : Set Fˣ)

/-- Explicit unfolding of `tetraWeakCap`. -/
theorem tetraWeakCap_def {F : Type*} [Field F] (H : Subgroup Fˣ) :
    tetraWeakCap H = tetraConfigSet (H : Set Fˣ) (H : Set Fˣ)ᶜ (H : Set Fˣ)
      (H : Set Fˣ) (H : Set Fˣ)ᶜ (H : Set Fˣ) := rfl
/-- Every fundamental point $P_i$ belongs to `tetraWeakCap H`. -/
@[simp]
theorem fundamentalPoint_mem_tetraWeakCap {F : Type*} [Field F] (H : Subgroup Fˣ) (i : Fin 4) :
    fundamentalPoint 3 F i ∈ tetraWeakCap H :=
  fundamentalPoint_mem_tetraConfigSet _ _ _ _ _ _ i
/-- `tetraWeakCap H` is contained in the six edges of the fundamental tetrahedron. -/
theorem tetraWeakCap_subset_simplexEdges {F : Type*} [Field F] (H : Subgroup Fˣ) :
    tetraWeakCap H ⊆ simplexEdges (fundamentalPoint 3 F) :=
  tetraConfigSet_subset_simplexEdges _ _ _ _ _ _

/-- For every field $F$ and every subgroup $H \le F^\times$, `tetraWeakCap H` is a weak cap in
$\mathrm{PG}(3, F)$ with respect to the standard fundamental tetrahedron. -/
theorem isWeakCap_tetraWeakCap {F : Type*} [Field F] (H : Subgroup Fˣ) :
    IsWeakCap (fundamentalPoint 3 F) (tetraWeakCap H) := by
  rw [tetraWeakCap_def]; refine isWeakCap_tetraConfigSet_of_no_face_mul ?_ ?_ ?_ ?_
  · intro a ha b hb d hd heq; exact hb (heq ▸ H.mul_mem ha hd)
  · intro a ha c hc e he heq
    exact he ((by rw [← heq, inv_mul_cancel_left] : e = a⁻¹ * c) ▸ H.mul_mem (H.inv_mem ha) hc)
  · intro b hb c hc f hf heq
    exact hb ((by rw [← heq, mul_inv_cancel_right] : b = c * f⁻¹) ▸ H.mul_mem hc (H.inv_mem hf))
  · intro d hd e he f hf heq; exact he (heq ▸ H.mul_mem hd hf)

/-- Over a finite field $F$ of order $q$, `tetraWeakCap H` has exact size $2(q + 1 + |H|)$. -/
theorem ncard_tetraWeakCap {F : Type*} [Field F] [Fintype F] (H : Subgroup Fˣ) :
    Set.ncard (tetraWeakCap H) = 2 * (Fintype.card F + 1 + Nat.card H) := by
  classical
  rw [tetraWeakCap_def, ncard_tetraConfigSet]
  have hH : Set.ncard (H : Set Fˣ) = Nat.card H := rfl
  have hsum : Set.ncard (H : Set Fˣ) + Set.ncard (H : Set Fˣ)ᶜ = Fintype.card F - 1 := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_units]
  have hF_ge : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [hH] at hsum ⊢; omega

private def unitSquareSubgroup (F : Type*) [Field F] : Subgroup Fˣ :=
  (powMonoidHom 2 : Fˣ →* Fˣ).range
private lemma mem_unitSquareSubgroup_iff {F : Type*} [Field F] {u : Fˣ} :
    u ∈ unitSquareSubgroup F ↔ IsSquare u :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x, by simpa [sq] using hx.symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, by simpa [sq] using hx.symm⟩⟩
private lemma card_unitSquareSubgroup_odd {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) :
    Nat.card (unitSquareSubgroup F) = (Fintype.card F - 1) / 2 := by
  classical
  rw [unitSquareSubgroup, IsCyclic.card_powMonoidHom_range Fˣ 2, Nat.card_eq_fintype_card,
    Fintype.card_units]
  obtain ⟨k, hk⟩ := hodd; rw [Nat.gcd_eq_right ⟨k, by omega⟩]

/-- Over a finite field $F$ of odd order $q$, taking $H \le F^\times$ to be the subgroup of
nonzero squares yields a weak cap $S$ of size $3q + 1$ supported on the edges of the fundamental
tetrahedron, containing all four fundamental points, and meeting every open edge interior in
exactly $(q - 1) / 2$ points. -/
theorem exists_tetraWeakCap_odd {F : Type*} [Field F] [Fintype F] (hodd : Odd (Fintype.card F)) :
    ∃ S : Set (PG 3 F), IsWeakCap (fundamentalPoint 3 F) S ∧
      S ⊆ simplexEdges (fundamentalPoint 3 F) ∧ (∀ i, fundamentalPoint 3 F i ∈ S) ∧
      (∀ i j, i ≠ j →
        Set.ncard (S ∩ edgeInterior (fundamentalPoint 3 F) i j) = (Fintype.card F - 1) / 2) ∧
      Set.ncard S = 3 * Fintype.card F + 1 := by
  classical
  let H := unitSquareSubgroup F
  have hcardH : Nat.card H = (Fintype.card F - 1) / 2 := card_unitSquareSubgroup_odd hodd
  have hncardH : Set.ncard (H : Set Fˣ) = (Fintype.card F - 1) / 2 := hcardH
  have hsum : Set.ncard (H : Set Fˣ) + Set.ncard (H : Set Fˣ)ᶜ = Fintype.card F - 1 := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_units]
  obtain ⟨m, hm⟩ := hodd
  have hncardHc : Set.ncard (H : Set Fˣ)ᶜ = (Fintype.card F - 1) / 2 := by omega
  refine ⟨tetraWeakCap H, isWeakCap_tetraWeakCap H, tetraWeakCap_subset_simplexEdges H,
    fundamentalPoint_mem_tetraWeakCap H, fun i j hij ↦ ?_, ?_⟩
  · rw [tetraWeakCap_def]
    exact ncard_tetraConfigSet_inter_edgeInterior_eq hncardH hncardHc hncardH hncardH hncardHc
      hncardH hij
  · rw [ncard_tetraWeakCap H, hcardH]; omega

/-- Symmetric tetrahedral point set assigning the set $K = \{u \in F^\times : \neg
\mathrm{IsSquare}(u)\}$ of nonsquare units to all six open edges of the fundamental tetrahedron
in $\mathrm{PG}(3, F)$. -/
@[expose] def tetraNonsquareCap (F : Type*) [Field F] : Set (PG 3 F) :=
  tetraConfigSet {u : Fˣ | ¬ IsSquare u} {u : Fˣ | ¬ IsSquare u} {u : Fˣ | ¬ IsSquare u}
    {u : Fˣ | ¬ IsSquare u} {u : Fˣ | ¬ IsSquare u} {u : Fˣ | ¬ IsSquare u}

/-- Explicit unfolding of `tetraNonsquareCap`. -/
theorem tetraNonsquareCap_def (F : Type*) [Field F] :
    tetraNonsquareCap F =
      tetraConfigSet {u : Fˣ | ¬ IsSquare u} {u : Fˣ | ¬ IsSquare u} {u : Fˣ | ¬ IsSquare u}
        {u : Fˣ | ¬ IsSquare u} {u : Fˣ | ¬ IsSquare u} {u : Fˣ | ¬ IsSquare u} := rfl

private lemma mul_isSquare_of_not_isSquare {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {u v : Fˣ} (hu : ¬ IsSquare u) (hv : ¬ IsSquare v) :
    IsSquare (u * v) := by
  have hmod : Fintype.card F % 2 = 1 := Nat.odd_iff.mp hodd
  have hchar : ringChar F ≠ 2 := fun h2 ↦ by
    have hev := FiniteField.even_card_of_char_two h2; omega
  rw [FiniteField.unit_isSquare_iff hchar] at hu hv ⊢
  have hu_neg : (u : F) ^ (Fintype.card F / 2) = -1 :=
    (FiniteField.pow_dichotomy hchar u.ne_zero).resolve_left
      fun h1 ↦ hu (Units.ext (by simpa using h1))
  have hv_neg : (v : F) ^ (Fintype.card F / 2) = -1 :=
    (FiniteField.pow_dichotomy hchar v.ne_zero).resolve_left
      fun h1 ↦ hv (Units.ext (by simpa using h1))
  ext; push_cast; rw [mul_pow, hu_neg, hv_neg, neg_mul_neg, one_mul]

/-- Over a finite field $F$ of odd order $q$, the symmetric nonsquare tetrahedral configuration
`tetraNonsquareCap F` is a weak cap in $\mathrm{PG}(3, F)$. -/
theorem isWeakCap_tetraNonsquareCap {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : IsWeakCap (fundamentalPoint 3 F) (tetraNonsquareCap F) := by
  rw [tetraNonsquareCap_def]
  refine isWeakCap_tetraConfigSet_of_no_face_mul ?_ ?_ ?_ ?_ <;>
    exact fun _ h1 _ h2 _ h3 heq ↦ h2 (heq ▸ mul_isSquare_of_not_isSquare hodd h1 h3)

/-- Over a finite field $F$ of odd order $q$, `tetraNonsquareCap F` has exact size $3q + 1$. -/
theorem ncard_tetraNonsquareCap {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : Set.ncard (tetraNonsquareCap F) = 3 * Fintype.card F + 1 := by
  classical
  have hK_eq : ({u : Fˣ | ¬ IsSquare u} : Set Fˣ) = (unitSquareSubgroup F : Set Fˣ)ᶜ := by
    ext u; simp [mem_unitSquareSubgroup_iff]
  have hcardH : Set.ncard (unitSquareSubgroup F : Set Fˣ) = (Fintype.card F - 1) / 2 :=
    card_unitSquareSubgroup_odd hodd
  have hsum : Set.ncard (unitSquareSubgroup F : Set Fˣ) +
      Set.ncard (unitSquareSubgroup F : Set Fˣ)ᶜ = Fintype.card F - 1 := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_units]
  obtain ⟨m, hm⟩ := hodd; rw [tetraNonsquareCap_def, ncard_tetraConfigSet, hK_eq]; omega

end WeakCapConstruction

/-! ### Tetrahedral Balanced Quasi-Arcs via Index-$4$ Cosets -/

section TetrahedralBalancedQuasiArc

/-- Coset-based tetrahedral point configuration in $\mathrm{PG}(3, F)$ associated with a subgroup
$G \le F^\times$ and coset representative $\omega \in F^\times$, assigning $G$ to edges
$P_0P_1, P_1P_2, P_2P_3$ and $\omega G, \omega^2 G, \omega^3 G$ to edges
$P_0P_2, P_0P_3, P_1P_3$. -/
@[expose] def tetraWeakArc {F : Type*} [Field F] (G : Subgroup Fˣ) (ω : Fˣ) : Set (PG 3 F) :=
  tetraConfigSet (G : Set Fˣ) (ω • (G : Set Fˣ)) ((ω ^ 2) • (G : Set Fˣ))
    (G : Set Fˣ) ((ω ^ 3) • (G : Set Fˣ)) (G : Set Fˣ)

/-- Explicit unfolding of `tetraWeakArc`. -/
theorem tetraWeakArc_def {F : Type*} [Field F] (G : Subgroup Fˣ) (ω : Fˣ) :
    tetraWeakArc G ω =
      tetraConfigSet (G : Set Fˣ) (ω • (G : Set Fˣ)) ((ω ^ 2) • (G : Set Fˣ))
        (G : Set Fˣ) ((ω ^ 3) • (G : Set Fˣ)) (G : Set Fˣ) := rfl

/-- Every standard fundamental point $P_i$ belongs to `tetraWeakArc G ω`. -/
@[simp]
theorem fundamentalPoint_mem_tetraWeakArc {F : Type*} [Field F] (G : Subgroup Fˣ) (ω : Fˣ)
    (i : Fin 4) : fundamentalPoint 3 F i ∈ tetraWeakArc G ω :=
  fundamentalPoint_mem_tetraConfigSet _ _ _ _ _ _ i

/-- `tetraWeakArc G ω` is supported on `simplexEdges (fundamentalPoint 3 F)`. -/
theorem tetraWeakArc_subset_simplexEdges {F : Type*} [Field F] (G : Subgroup Fˣ) (ω : Fˣ) :
    tetraWeakArc G ω ⊆ simplexEdges (fundamentalPoint 3 F) :=
  tetraConfigSet_subset_simplexEdges _ _ _ _ _ _

private lemma mk_eq_one_of_mem {F : Type*} [Field F] {G : Subgroup Fˣ} {x : Fˣ}
    (hx : x ∈ (G : Set Fˣ)) : QuotientGroup.mk' G x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
private lemma mk_eq_of_mem_coset {F : Type*} [Field F] {G : Subgroup Fˣ} {c x : Fˣ}
    (hx : x ∈ c • (G : Set Fˣ)) : QuotientGroup.mk' G x = QuotientGroup.mk' G c := by
  obtain ⟨g, hg, rfl⟩ := hx; change QuotientGroup.mk' G (c * g) = QuotientGroup.mk' G c
  rw [map_mul, mk_eq_one_of_mem hg, MulOneClass.mul_one (QuotientGroup.mk' G c)]

private lemma orderOf_four_props {Q : Type*} [Group Q] {q : Q} (hq : orderOf q = 4) :
    q ≠ 1 ∧ q ^ 2 ≠ 1 ∧ q ^ 3 ≠ 1 ∧ q ^ 4 = 1 ∧
      q ≠ q ^ 2 ∧ q ≠ q ^ 3 ∧ q ^ 3 ≠ q ^ 2 := by
  have h1 : q ≠ 1 := by simpa using pow_ne_one_of_lt_orderOf (n := 1) (by decide) (by omega)
  have h2 : q ^ 2 ≠ 1 := pow_ne_one_of_lt_orderOf (n := 2) (by decide) (by omega)
  have h3 : q ^ 3 ≠ 1 := pow_ne_one_of_lt_orderOf (n := 3) (by decide) (by omega)
  refine ⟨h1, h2, h3, hq ▸ pow_orderOf_eq_one q,
    fun h ↦ h1 <| mul_left_cancel (a := q) (by rw [← sq, mul_one]; exact h.symm),
    fun h ↦ h2 <| mul_left_cancel (a := q) (by rw [← pow_succ', mul_one]; exact h.symm),
    fun h ↦ h1 <| mul_left_cancel (a := q ^ 2) (by rw [← pow_succ, mul_one]; exact h)⟩

/-- Whenever $\omega \bmod G$ has order $4$ in $F^\times / G$, `tetraWeakArc G ω` is a subset of
the subgroup weak cap `tetraWeakCap (G ⊔ Subgroup.zpowers (ω ^ 2))`. -/
theorem tetraWeakArc_subset_tetraWeakCap {F : Type*} [Field F] {G : Subgroup Fˣ} {ω : Fˣ}
    (hω : orderOf (QuotientGroup.mk ω : Fˣ ⧸ G) = 4) :
    tetraWeakArc G ω ⊆ tetraWeakCap (G ⊔ Subgroup.zpowers (ω ^ 2)) := by
  let H : Subgroup Fˣ := G ⊔ Subgroup.zpowers (ω ^ 2)
  let π : Fˣ →* Fˣ ⧸ G := QuotientGroup.mk' G; let qω : Fˣ ⧸ G := π ω
  rcases orderOf_four_props (q := qω) hω with ⟨hq1, _, hq3, hq4, hq12, _, hq32⟩
  have hmemH_iff : ∀ x : Fˣ, x ∈ H → π x = 1 ∨ π x = qω ^ 2 := fun x hx ↦ by
    obtain ⟨g, hg, z, hz, rfl⟩ := Subgroup.mem_sup.mp hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    have hmk : π (g * (ω ^ 2) ^ n) = (qω ^ 2) ^ n := by
      rw [map_mul, mk_eq_one_of_mem hg, map_zpow, map_pow]
      exact MulOneClass.one_mul ((qω ^ 2) ^ n)
    rw [hmk]
    have hsq2 : (qω ^ 2) ^ (2 : ℤ) = 1 := by
      change (qω ^ 2) ^ (2 : ℕ) = 1; rw [← pow_mul]; exact hq4
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; rw [(by omega : k + k = 2 * k), zpow_mul (qω ^ 2) 2 k, hsq2, one_zpow]
    · right; rw [zpow_add, zpow_mul (qω ^ 2) 2 k, hsq2, one_zpow, zpow_one]
      exact MulOneClass.one_mul (qω ^ 2)
  have hG_sub : (G : Set Fˣ) ⊆ (H : Set Fˣ) := SetLike.coe_subset_coe.mpr le_sup_left
  have hZ_sub : (Subgroup.zpowers (ω ^ 2) : Set Fˣ) ⊆ (H : Set Fˣ) :=
    SetLike.coe_subset_coe.mpr le_sup_right
  have hω2_sub : (ω ^ 2) • (G : Set Fˣ) ⊆ (H : Set Fˣ) := by
    rintro _ ⟨g, hg, rfl⟩; exact H.mul_mem (hZ_sub (Subgroup.mem_zpowers (ω ^ 2))) (hG_sub hg)
  have hω1_sub : ω • (G : Set Fˣ) ⊆ (H : Set Fˣ)ᶜ := fun x hx hxH ↦ by
    have hqx : π x = qω := mk_eq_of_mem_coset hx
    rcases hmemH_iff x hxH with h1 | h2
    · exact hq1 (hqx.symm.trans h1)
    · exact hq12 (hqx.symm.trans h2)
  have hω3_sub : (ω ^ 3) • (G : Set Fˣ) ⊆ (H : Set Fˣ)ᶜ := fun x hx hxH ↦ by
    have hqx : π x = qω ^ 3 := by rw [mk_eq_of_mem_coset hx, map_pow]
    rcases hmemH_iff x hxH with h1 | h2
    · exact hq3 (hqx.symm.trans h1)
    · exact hq32 (hqx.symm.trans h2)
  rw [tetraWeakArc_def, tetraWeakCap_def]
  exact tetraConfigSet_mono hG_sub hω1_sub hω2_sub hG_sub hω3_sub hG_sub

/-- Whenever $\omega \bmod G$ has order $4$ in $F^\times / G$, `tetraWeakArc G ω` is a weak cap in
$\mathrm{PG}(3, F)$. -/
theorem isWeakCap_tetraWeakArc {F : Type*} [Field F] {G : Subgroup Fˣ} {ω : Fˣ}
    (hω : orderOf (QuotientGroup.mk ω : Fˣ ⧸ G) = 4) :
    IsWeakCap (fundamentalPoint 3 F) (tetraWeakArc G ω) := by
  rw [isWeakCap_iff]; intro L hL
  let H := G ⊔ Subgroup.zpowers (ω ^ 2)
  have hfin : ((L : Set (PG 3 F)) ∩ tetraWeakCap H).Finite :=
    (finite_generalLine_inter_simplexEdges hL).subset
      (Set.inter_subset_inter_right _ (tetraWeakCap_subset_simplexEdges H))
  exact ⟨hfin.subset (Set.inter_subset_inter_right _ (tetraWeakArc_subset_tetraWeakCap hω)),
    (Set.ncard_le_ncard (Set.inter_subset_inter_right _
      (tetraWeakArc_subset_tetraWeakCap hω)) hfin).trans (isWeakCap_tetraWeakCap H L hL).2⟩

private lemma card_fin6_le_three_of_no_face_or_fourCycle (M : Finset (Fin 6))
    (h123 : ¬ (0 ∈ M ∧ 1 ∈ M ∧ 3 ∈ M)) (h124 : ¬ (0 ∈ M ∧ 2 ∈ M ∧ 4 ∈ M))
    (h134 : ¬ (1 ∈ M ∧ 2 ∈ M ∧ 5 ∈ M)) (h234 : ¬ (3 ∈ M ∧ 4 ∈ M ∧ 5 ∈ M))
    (hc1 : ¬ (0 ∈ M ∧ 1 ∈ M ∧ 4 ∈ M ∧ 5 ∈ M)) (hc2 : ¬ (0 ∈ M ∧ 2 ∈ M ∧ 3 ∈ M ∧ 5 ∈ M))
    (hc3 : ¬ (1 ∈ M ∧ 2 ∈ M ∧ 3 ∈ M ∧ 4 ∈ M)) : M.card ≤ 3 := by
  classical
  have hcard : M.card = ∑ k : Fin 6, if k ∈ M then 1 else 0 := by
    rw [← Finset.card_filter, Finset.filter_univ_mem]
  rw [hcard, Fin.sum_univ_six]
  by_cases m0 : (0 : Fin 6) ∈ M <;> by_cases m1 : (1 : Fin 6) ∈ M <;>
    by_cases m2 : (2 : Fin 6) ∈ M <;> by_cases m3 : (3 : Fin 6) ∈ M <;>
    by_cases m4 : (4 : Fin 6) ∈ M <;> by_cases m5 : (5 : Fin 6) ∈ M
  all_goals first
    | exact (h123 ⟨m0, m1, m3⟩).elim | exact (h124 ⟨m0, m2, m4⟩).elim
    | exact (h134 ⟨m1, m2, m5⟩).elim | exact (h234 ⟨m3, m4, m5⟩).elim
    | exact (hc1 ⟨m0, m1, m4, m5⟩).elim | exact (hc2 ⟨m0, m2, m3, m5⟩).elim
    | exact (hc3 ⟨m1, m2, m3, m4⟩).elim | simp [m0, m1, m2, m3, m4, m5]

/-- Whenever $\omega \bmod G$ has order $4$ in $F^\times / G$, `tetraWeakArc G ω` is a weak arc in
$\mathrm{PG}(3, F)$ with respect to the standard fundamental tetrahedron: every general plane
avoids meeting `tetraWeakArc G ω` in both $3$-edge faces and $4$-cycles ($bf = ae$, $c = adf$,
$be = cd$), so it contains at most $3$ points of `tetraWeakArc G ω`. -/
theorem isWeakArc_tetraWeakArc {F : Type*} [Field F] {G : Subgroup Fˣ} {ω : Fˣ}
    (hω : orderOf (QuotientGroup.mk ω : Fˣ ⧸ G) = 4) :
    IsWeakArc (fundamentalPoint 3 F) (tetraWeakArc G ω) := by
  classical
  rw [isWeakArc_iff, Fintype.card_fin]; intro W hW
  obtain ⟨u, rfl⟩ := (isGeneralHyperplane_fundamentalPoint_iff W).mp hW
  let a : Fˣ := (u 1)⁻¹ * u 0; let b : Fˣ := -((u 2)⁻¹ * u 0); let c : Fˣ := -((u 3)⁻¹ * u 0)
  let d : Fˣ := -((u 2)⁻¹ * u 1); let e : Fˣ := -((u 3)⁻¹ * u 1); let f : Fˣ := (u 3)⁻¹ * u 2
  have had_b : a * d = b := by ext; simp [a, d, b]; field_simp [(u 1).ne_zero]
  have hae_c : a * e = c := by ext; simp [a, e, c]; field_simp [(u 1).ne_zero]
  have hbf_c : b * f = c := by ext; simp [b, f, c]; field_simp [(u 2).ne_zero]
  have hdf_e : d * f = e := by ext; simp [d, f, e]; field_simp [(u 2).ne_zero]
  have hbf_ae : b * f = a * e := hbf_c.trans hae_c.symm
  have hadf_c : a * d * f = c := by rw [had_b, hbf_c]
  have hbe_cd : b * e = c * d := by rw [← had_b, ← hae_c]; ac_rfl
  let pt : Fin 6 → PG 3 F :=
    ![tetraEdgePoint12 a, tetraEdgePoint13 b, tetraEdgePoint14 c,
      tetraEdgePoint23 d, tetraEdgePoint24 e, tetraEdgePoint34 f]
  let hitPred : Fin 6 → Prop
    | 0 => a ∈ (G : Set Fˣ) | 1 => b ∈ ω • (G : Set Fˣ) | 2 => c ∈ (ω ^ 2) • (G : Set Fˣ)
    | 3 => d ∈ (G : Set Fˣ) | 4 => e ∈ (ω ^ 3) • (G : Set Fˣ) | 5 => f ∈ (G : Set Fˣ)
  let M : Finset (Fin 6) := Finset.univ.filter hitPred
  have hmM : ∀ {k : Fin 6}, k ∈ M ↔ hitPred k := fun {k} ↦
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ k))
  have hsub_image : ((coordHyperplane (fun i ↦ (u i : F)) : Set (PG 3 F)) ∩ tetraWeakArc G ω) ⊆
      pt '' (M : Set (Fin 6)) := by
    rintro x ⟨hxW, hxS⟩
    rw [tetraWeakArc_def] at hxS; simp only [tetraConfigSet_def, Set.mem_union] at hxS
    rcases hxS with ((((((⟨i, rfl⟩ | ⟨a', ha', rfl⟩) | ⟨b', hb', rfl⟩) | ⟨c', hc', rfl⟩) |
        ⟨d', hd', rfl⟩) | ⟨e', he', rfl⟩) | ⟨f', hf', rfl⟩)
    · exact ((u i).ne_zero ((fundamentalPoint_mem_coordHyperplane_iff i).mp hxW)).elim
    · cases (tetraEdgePoint12_mem_coordHyperplane_iff u a').mp hxW; exact ⟨0, hmM.mpr ha', rfl⟩
    · cases (tetraEdgePoint13_mem_coordHyperplane_iff u b').mp hxW; exact ⟨1, hmM.mpr hb', rfl⟩
    · cases (tetraEdgePoint14_mem_coordHyperplane_iff u c').mp hxW; exact ⟨2, hmM.mpr hc', rfl⟩
    · cases (tetraEdgePoint23_mem_coordHyperplane_iff u d').mp hxW; exact ⟨3, hmM.mpr hd', rfl⟩
    · cases (tetraEdgePoint24_mem_coordHyperplane_iff u e').mp hxW; exact ⟨4, hmM.mpr he', rfl⟩
    · cases (tetraEdgePoint34_mem_coordHyperplane_iff u f').mp hxW; exact ⟨5, hmM.mpr hf', rfl⟩
  let π : Fˣ →* Fˣ ⧸ G := QuotientGroup.mk' G; let qω : Fˣ ⧸ G := π ω
  rcases orderOf_four_props (q := qω) hω with ⟨hq1, hq2, hq3, hq4, hq12, hq13, hq32⟩
  have hM_le : M.card ≤ 3 := by
    refine card_fin6_le_three_of_no_face_or_fourCycle M ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro ⟨h0, h1, h3⟩; rw [hmM] at h0 h1 h3
      have hrel : π a * π d = π b := by rw [← map_mul, had_b]
      rw [mk_eq_one_of_mem h0, mk_eq_one_of_mem h3, mk_eq_of_mem_coset h1,
        MulOneClass.one_mul (1 : Fˣ ⧸ G)] at hrel
      exact hq1 hrel.symm
    · rintro ⟨h0, h2, h4⟩; rw [hmM] at h0 h2 h4
      have hrel : π a * π e = π c := by rw [← map_mul, hae_c]
      rw [mk_eq_one_of_mem h0, mk_eq_of_mem_coset h4, mk_eq_of_mem_coset h2,
        map_pow, map_pow, MulOneClass.one_mul (qω ^ 3)] at hrel; exact hq32 hrel
    · rintro ⟨h1, h2, h5⟩; rw [hmM] at h1 h2 h5
      have hrel : π b * π f = π c := by rw [← map_mul, hbf_c]
      rw [mk_eq_of_mem_coset h1, mk_eq_one_of_mem h5, mk_eq_of_mem_coset h2, map_pow,
        MulOneClass.mul_one qω] at hrel; exact hq12 hrel
    · rintro ⟨h3, h4, h5⟩; rw [hmM] at h3 h4 h5
      have hrel : π d * π f = π e := by rw [← map_mul, hdf_e]
      rw [mk_eq_one_of_mem h3, mk_eq_one_of_mem h5, mk_eq_of_mem_coset h4, map_pow,
        MulOneClass.one_mul (1 : Fˣ ⧸ G)] at hrel; exact hq3 hrel.symm
    · rintro ⟨h0, h1, h4, h5⟩; rw [hmM] at h0 h1 h4 h5
      have hrel : π b * π f = π a * π e := by rw [← map_mul, ← map_mul, hbf_ae]
      rw [mk_eq_of_mem_coset h1, mk_eq_one_of_mem h5, mk_eq_one_of_mem h0,
        mk_eq_of_mem_coset h4, map_pow, MulOneClass.mul_one qω,
        MulOneClass.one_mul (qω ^ 3)] at hrel; exact hq13 hrel
    · rintro ⟨h0, h2, h3, h5⟩; rw [hmM] at h0 h2 h3 h5
      have hrel : π a * π d * π f = π c := by rw [← map_mul, ← map_mul, hadf_c]
      rw [mk_eq_one_of_mem h0, mk_eq_one_of_mem h3, mk_eq_one_of_mem h5,
        mk_eq_of_mem_coset h2, map_pow, MulOneClass.one_mul (1 : Fˣ ⧸ G),
        MulOneClass.one_mul (1 : Fˣ ⧸ G)] at hrel; exact hq2 hrel.symm
    · rintro ⟨h1, h2, h3, h4⟩; rw [hmM] at h1 h2 h3 h4
      have hrel : π b * π e = π c * π d := by rw [← map_mul, ← map_mul, hbe_cd]
      rw [mk_eq_of_mem_coset h1, mk_eq_of_mem_coset h4, mk_eq_of_mem_coset h2,
        mk_eq_one_of_mem h3, map_pow, map_pow, MulOneClass.mul_one (qω ^ 2)] at hrel
      have hrel' : qω ^ 4 = qω ^ 2 := by
        calc qω ^ 4 = qω * qω ^ 3 := by rw [pow_succ']
          _ = qω ^ 2 := hrel
      exact hq2 (hq4 ▸ hrel').symm
  have hncard_le : Set.ncard ((coordHyperplane (fun i ↦ (u i : F)) : Set (PG 3 F)) ∩
      tetraWeakArc G ω) ≤ (M.image pt).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_image]
    exact Set.ncard_le_ncard hsub_image
      ((M.image pt).finite_toSet.subset (by rw [Finset.coe_image]))
  exact ⟨(finite_coordHyperplane_inter_simplexEdges u).subset
      (Set.inter_subset_inter_right _ (tetraWeakArc_subset_simplexEdges G ω)),
    hncard_le.trans (Finset.card_image_le.trans hM_le)⟩

private lemma ncard_smul_subgroup {F : Type*} [Field F] (G : Subgroup Fˣ) (c : Fˣ) :
    Set.ncard (c • (G : Set Fˣ)) = Nat.card G := by
  have heq : c • (G : Set Fˣ) = (fun g : Fˣ ↦ c * g) '' (G : Set Fˣ) := rfl
  rw [heq, Set.ncard_image_of_injective _ (mul_right_injective c)]; rfl

private lemma four_mul_card_of_index_four {F : Type*} [Field F] [Fintype F]
    {G : Subgroup Fˣ} (hG : G.index = 4) : 4 * Nat.card G = Fintype.card F - 1 := by
  classical
  have h := G.card_mul_index
  have hu : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  rw [hG, mul_comm, hu] at h; exact h

/-- Over a finite field $F$ of order $q$, if $G \le F^\times$ has index $4$ and $\omega \bmod G$
has order $4$ in $F^\times / G$, then `tetraWeakArc G ω` is a balanced quasi-arc of parameter
$(q - 1) / 4$ in $\mathrm{PG}(3, F)$ with respect to the standard fundamental tetrahedron. -/
theorem isBalancedQuasiArc_tetraWeakArc {F : Type*} [Field F] [Fintype F]
    {G : Subgroup Fˣ} {ω : Fˣ} (hG : G.index = 4)
    (hω : orderOf (QuotientGroup.mk ω : Fˣ ⧸ G) = 4) :
    IsBalancedQuasiArc (fundamentalPoint 3 F) ((Fintype.card F - 1) / 4) (tetraWeakArc G ω) := by
  have h4 : 4 * Nat.card G = Fintype.card F - 1 := four_mul_card_of_index_four hG
  have hcardG : Nat.card G = (Fintype.card F - 1) / 4 := by omega
  have hG_nc : Set.ncard (G : Set Fˣ) = (Fintype.card F - 1) / 4 := hcardG
  have hc_nc : ∀ c : Fˣ, Set.ncard (c • (G : Set Fˣ)) = (Fintype.card F - 1) / 4 :=
    fun c ↦ (ncard_smul_subgroup G c).trans hcardG
  rw [isBalancedQuasiArc_iff]
  refine ⟨isWeakArc_tetraWeakArc hω, fundamentalPoint_mem_tetraWeakArc G ω,
    tetraWeakArc_subset_simplexEdges G ω, fun i j hij ↦ ?_⟩
  rw [tetraWeakArc_def]
  exact ⟨Set.toFinite _, ncard_tetraConfigSet_inter_edgeInterior_eq hG_nc (hc_nc ω) (hc_nc (ω ^ 2))
    hG_nc (hc_nc (ω ^ 3)) hG_nc hij⟩

/-- Over a finite field $F$ of order $q$, if $G \le F^\times$ has index $4$, then
$2 \cdot |\mathrm{tetraWeakArc}(G, \omega)| = 3q + 5$. -/
theorem two_mul_ncard_tetraWeakArc {F : Type*} [Field F] [Fintype F]
    {G : Subgroup Fˣ} (hG : G.index = 4) (ω : Fˣ) :
    2 * Set.ncard (tetraWeakArc G ω) = 3 * Fintype.card F + 5 := by
  have h4 : 4 * Nat.card G = Fintype.card F - 1 := four_mul_card_of_index_four hG
  have hF_ge : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hG_ncard : Set.ncard (G : Set Fˣ) = Nat.card G := rfl
  rw [tetraWeakArc_def, ncard_tetraConfigSet, ncard_smul_subgroup, ncard_smul_subgroup,
    ncard_smul_subgroup, hG_ncard]; omega

/-- Over a finite field $F$ of order $q$, if $G \le F^\times$ has index $4$, then
`tetraWeakArc G ω` has exact cardinality $(3q + 5) / 2$. -/
theorem ncard_tetraWeakArc {F : Type*} [Field F] [Fintype F]
    {G : Subgroup Fˣ} (hG : G.index = 4) (ω : Fˣ) :
    Set.ncard (tetraWeakArc G ω) = (3 * Fintype.card F + 5) / 2 := by
  have h2 := two_mul_ncard_tetraWeakArc hG ω; omega

/-- Over any finite field $F$ satisfying $|F| \equiv 1 \pmod{4}$, the cyclic multiplicative group
$F^\times$ admits an index-$4$ subgroup $G \le F^\times$ and a generator $\omega \in F^\times$ of
the cyclic quotient $F^\times / G$ of order $4$. -/
theorem exists_index_four_and_quotient_generator_of_card_mod_four_eq_one
    {F : Type*} [Field F] [Fintype F] (hF : Fintype.card F % 4 = 1) :
    ∃ (G : Subgroup Fˣ) (ω : Fˣ),
      G.index = 4 ∧ orderOf (QuotientGroup.mk ω : Fˣ ⧸ G) = 4 := by
  classical
  obtain ⟨ω, hω_gen⟩ := IsCyclic.exists_generator (α := Fˣ)
  let G : Subgroup Fˣ := (powMonoidHom 4 : Fˣ →* Fˣ).range
  have hF_ge : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hG_idx : G.index = 4 := by
    rw [IsCyclic.index_powMonoidHom_range Fˣ 4, Nat.card_eq_fintype_card, Fintype.card_units]
    exact Nat.gcd_eq_right ⟨(Fintype.card F - 1) / 4, by omega⟩
  have hq_gen : Subgroup.zpowers (QuotientGroup.mk ω : Fˣ ⧸ G) = ⊤ := by
    rw [eq_top_iff]; intro q _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hω_gen x)
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, by rw [QuotientGroup.mk_zpow]⟩
  have hω_ord : orderOf (QuotientGroup.mk ω : Fˣ ⧸ G) = 4 := by
    rw [← Nat.card_zpowers, hq_gen, Subgroup.card_top]; exact hG_idx
  exact ⟨G, ω, hG_idx, hω_ord⟩

/-- Over any finite field $F$ with $q = |F| \equiv 1 \pmod{4}$, there exists a balanced quasi-arc
in $\mathrm{PG}(3, F)$ with respect to the standard fundamental tetrahedron of parameter
$(q - 1) / 4$ and exact size $(3q + 5) / 2$. -/
theorem exists_tetraWeakArc_of_card_mod_four_eq_one
    {F : Type*} [Field F] [Fintype F] (hF : Fintype.card F % 4 = 1) :
    ∃ S : Set (PG 3 F),
      IsBalancedQuasiArc (fundamentalPoint 3 F) ((Fintype.card F - 1) / 4) S ∧
      Set.ncard S = (3 * Fintype.card F + 5) / 2 := by
  obtain ⟨G, ω, hG, hω⟩ := exists_index_four_and_quotient_generator_of_card_mod_four_eq_one hF
  exact ⟨tetraWeakArc G ω, isBalancedQuasiArc_tetraWeakArc hG hω, ncard_tetraWeakArc hG ω⟩

/-- Local primality witness `Fact (Nat.Prime 17)` providing `Field (ZMod 17)` for the explicit
$\mathbb{F}_{17}$ balanced quasi-arc witness. -/
local instance instFactPrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Concrete realization over $\mathbb{F}_{17}$ ($q = 17 \equiv 1 \pmod{4}$): there exists a
balanced quasi-arc in $\mathrm{PG}(3, \mathbb{F}_{17})$ of parameter $a = 4$ and exact size $28$. -/
theorem exists_isBalancedQuasiArc_pg_three_zmod_seventeen :
    ∃ S : Set (PG 3 (ZMod 17)),
      IsBalancedQuasiArc (fundamentalPoint 3 (ZMod 17)) 4 S ∧ Set.ncard S = 28 := by
  have hmod : Fintype.card (ZMod 17) % 4 = 1 := by rw [ZMod.card]
  simpa [ZMod.card] using exists_tetraWeakArc_of_card_mod_four_eq_one hmod

end TetrahedralBalancedQuasiArc

/-! ### Balanced Quasi-Arcs of Positive Parameter in $\mathrm{PG}(3, F)$ Are Weak Caps -/

section BalancedQuasiArcIsWeakCap

private lemma false_of_four_distinct_edge_points_on_coordHyperplane {F : Type*} [Field F]
    {S : Set (PG 3 F)} (hwa : IsWeakArc (fundamentalPoint 3 F) S)
    (hsubE : S ⊆ simplexEdges (fundamentalPoint 3 F)) (u : Fin 4 → Fˣ)
    {k₀ k₁ k₂ k₃ : Fin 6} (hk01 : k₀ < k₁) (hk12 : k₁ < k₂) (hk23 : k₂ < k₃) {p₀ p₁ p₂ p₃ : PG 3 F}
    (hp₀ : p₀ ∈ (coordHyperplane (fun i ↦ (u i : F)) : Set (PG 3 F)) ∩ S)
    (hp₁ : p₁ ∈ (coordHyperplane (fun i ↦ (u i : F)) : Set (PG 3 F)) ∩ S)
    (hp₂ : p₂ ∈ (coordHyperplane (fun i ↦ (u i : F)) : Set (PG 3 F)) ∩ S)
    (hp₃ : p₃ ∈ (coordHyperplane (fun i ↦ (u i : F)) : Set (PG 3 F)) ∩ S)
    (he₀ : p₀ ∈ tetraEdgePiece Set.univ Set.univ Set.univ Set.univ Set.univ Set.univ k₀)
    (he₁ : p₁ ∈ tetraEdgePiece Set.univ Set.univ Set.univ Set.univ Set.univ Set.univ k₁)
    (he₂ : p₂ ∈ tetraEdgePiece Set.univ Set.univ Set.univ Set.univ Set.univ Set.univ k₂)
    (he₃ : p₃ ∈ tetraEdgePiece Set.univ Set.univ Set.univ Set.univ Set.univ Set.univ k₃) :
    False := by
  classical
  let W := coordHyperplane (fun i ↦ (u i : F))
  have hW : IsGeneralHyperplane (fundamentalPoint 3 F) W :=
    (isGeneralHyperplane_fundamentalPoint_iff W).mpr ⟨u, rfl⟩
  have hfinW : ((W : Set (PG 3 F)) ∩ S).Finite :=
    (finite_coordHyperplane_inter_simplexEdges u).subset (Set.inter_subset_inter_right _ hsubE)
  have hne : ∀ {r s : Fin 6} {p q : PG 3 F}, r < s →
      p ∈ tetraEdgePiece Set.univ Set.univ Set.univ Set.univ Set.univ Set.univ r →
      q ∈ tetraEdgePiece Set.univ Set.univ Set.univ Set.univ Set.univ Set.univ s → p ≠ q :=
    fun hrs hp hq ↦
      Set.disjoint_iff_forall_ne.mp (disjoint_tetraEdgePiece_of_ne _ _ _ _ _ _ hrs.ne) hp hq
  let F4 : Finset (PG 3 F) := {p₀, p₁, p₂, p₃}
  have hcard4 : F4.card = 4 := by
    rw [Finset.card_insert_of_notMem (by
          simp [hne hk01 he₀ he₁, hne (hk01.trans hk12) he₀ he₂,
            hne ((hk01.trans hk12).trans hk23) he₀ he₃]),
      Finset.card_insert_of_notMem (by
          simp [hne hk12 he₁ he₂, hne (hk12.trans hk23) he₁ he₃]),
      Finset.card_insert_of_notMem (by simp [hne hk23 he₂ he₃]), Finset.card_singleton]
  have hsub4 : (F4 : Set (PG 3 F)) ⊆ (W : Set (PG 3 F)) ∩ S := fun w hw ↦ by
    simp only [F4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have h4le : 4 ≤ Set.ncard ((W : Set (PG 3 F)) ∩ S) := by
    rw [← hcard4, ← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub4 hfinW
  have hle3 := ((isWeakArc_iff.mp hwa) W hW).2; rw [Fintype.card_fin] at hle3; omega

/-- Every balanced quasi-arc $S \subseteq \mathrm{PG}(3, F)$ of parameter $a \ge 1$ with respect
to the standard fundamental tetrahedron is automatically a weak cap: if a general line met $S$ in
three points, those three points would lie on the three open edges of a face $P_iP_jP_k$, and
joining them to a fourth point of $S$ on an open edge through the opposite vertex $P_l$ would
span a general plane meeting $S$ in at least $4$ points, contradicting `IsWeakArc`. -/
theorem IsBalancedQuasiArc.isWeakCap_pg_three {F : Type*} [Field F] {a : ℕ}
    {S : Set (PG 3 F)} (ha : 1 ≤ a) (hB : IsBalancedQuasiArc (fundamentalPoint 3 F) a S) :
    IsWeakCap (fundamentalPoint 3 F) S := by
  rcases isBalancedQuasiArc_iff.mp hB with ⟨hwa, _, hsubE, hbal⟩
  have hS_tetra : S ⊆ tetraConfigSet (F := F) Set.univ Set.univ Set.univ
      Set.univ Set.univ Set.univ := by rwa [← simplexEdges_fundamentalPoint_three_eq]
  rw [isWeakCap_iff]; intro L hL
  refine ⟨(finite_generalLine_inter_simplexEdges hL).subset
    (Set.inter_subset_inter_right _ hsubE), ?_⟩
  by_contra hgt
  have hne_edge : ∀ {i j : Fin 4}, i ≠ j →
      (S ∩ edgeInterior (fundamentalPoint 3 F) i j).Nonempty := fun {i j} hij ↦
    Set.nonempty_of_ncard_ne_zero (by rw [(hbal i j hij).2]; omega)
  rcases face_relation_of_ncard_gt_two_on_generalLine hS_tetra hL (Nat.lt_of_not_ge hgt) with
    ⟨x, _, y, _, d, _, hx, hy, hz, hxy_eq⟩ | ⟨x, _, c, _, e, _, hx, hy, hz, hxe_eq⟩ |
    ⟨b, _, c, _, f, _, hx, hy, hz, hbf_eq⟩ | ⟨d, _, e, _, f, _, hx, hy, hz, hdf_eq⟩
  · obtain ⟨R, hRS, hRE⟩ := hne_edge (by decide : (0 : Fin 4) ≠ 3)
    obtain ⟨c, rfl⟩ := (range_tetraEdgePoint14 F).symm ▸ hRE
    let u : Fin 4 → Fˣ := ![1, x⁻¹, -y⁻¹, -c⁻¹]
    exact false_of_four_distinct_edge_points_on_coordHyperplane hwa hsubE u
      (k₀ := 0) (k₁ := 1) (k₂ := 2) (k₃ := 3) (by decide) (by decide) (by decide)
      ⟨(tetraEdgePoint12_mem_coordHyperplane_iff u x).mpr (by simp [u]), hx.2⟩
      ⟨(tetraEdgePoint13_mem_coordHyperplane_iff u y).mpr (by simp [u]), hy.2⟩
      ⟨(tetraEdgePoint14_mem_coordHyperplane_iff u c).mpr (by simp [u]), hRS⟩
      ⟨(tetraEdgePoint23_mem_coordHyperplane_iff u d).mpr (by
          simp only [u, Matrix.cons_val_one, Matrix.cons_val_two, ← hxy_eq]; ext; simp), hz.2⟩
      ⟨x, trivial, rfl⟩ ⟨y, trivial, rfl⟩ ⟨c, trivial, rfl⟩ ⟨d, trivial, rfl⟩
  · obtain ⟨R, hRS, hRE⟩ := hne_edge (by decide : (0 : Fin 4) ≠ 2)
    obtain ⟨b, rfl⟩ := (range_tetraEdgePoint13 F).symm ▸ hRE
    let u : Fin 4 → Fˣ := ![1, x⁻¹, -b⁻¹, -c⁻¹]
    exact false_of_four_distinct_edge_points_on_coordHyperplane hwa hsubE u
      (k₀ := 0) (k₁ := 1) (k₂ := 2) (k₃ := 4) (by decide) (by decide) (by decide)
      ⟨(tetraEdgePoint12_mem_coordHyperplane_iff u x).mpr (by simp [u]), hx.2⟩
      ⟨(tetraEdgePoint13_mem_coordHyperplane_iff u b).mpr (by simp [u]), hRS⟩
      ⟨(tetraEdgePoint14_mem_coordHyperplane_iff u c).mpr (by simp [u]), hy.2⟩
      ⟨(tetraEdgePoint24_mem_coordHyperplane_iff u e).mpr (by
          simp only [u, Matrix.cons_val_one, Matrix.cons_val_three, ← hxe_eq]; ext; simp), hz.2⟩
      ⟨x, trivial, rfl⟩ ⟨b, trivial, rfl⟩ ⟨c, trivial, rfl⟩ ⟨e, trivial, rfl⟩
  · obtain ⟨R, hRS, hRE⟩ := hne_edge (by decide : (0 : Fin 4) ≠ 1)
    obtain ⟨x, rfl⟩ := (range_tetraEdgePoint12 F).symm ▸ hRE
    let u : Fin 4 → Fˣ := ![1, x⁻¹, -b⁻¹, -c⁻¹]
    exact false_of_four_distinct_edge_points_on_coordHyperplane hwa hsubE u
      (k₀ := 0) (k₁ := 1) (k₂ := 2) (k₃ := 5) (by decide) (by decide) (by decide)
      ⟨(tetraEdgePoint12_mem_coordHyperplane_iff u x).mpr (by simp [u]), hRS⟩
      ⟨(tetraEdgePoint13_mem_coordHyperplane_iff u b).mpr (by simp [u]), hx.2⟩
      ⟨(tetraEdgePoint14_mem_coordHyperplane_iff u c).mpr (by simp [u]), hy.2⟩
      ⟨(tetraEdgePoint34_mem_coordHyperplane_iff u f).mpr (by
          simp only [u, Matrix.cons_val_two, Matrix.cons_val_three, ← hbf_eq]; ext; simp), hz.2⟩
      ⟨x, trivial, rfl⟩ ⟨b, trivial, rfl⟩ ⟨c, trivial, rfl⟩ ⟨f, trivial, rfl⟩
  · obtain ⟨R, hRS, hRE⟩ := hne_edge (by decide : (0 : Fin 4) ≠ 1)
    obtain ⟨x, rfl⟩ := (range_tetraEdgePoint12 F).symm ▸ hRE
    let u : Fin 4 → Fˣ := ![x, 1, -d⁻¹, -e⁻¹]
    exact false_of_four_distinct_edge_points_on_coordHyperplane hwa hsubE u
      (k₀ := 0) (k₁ := 3) (k₂ := 4) (k₃ := 5) (by decide) (by decide) (by decide)
      ⟨(tetraEdgePoint12_mem_coordHyperplane_iff u x).mpr (by simp [u]), hRS⟩
      ⟨(tetraEdgePoint23_mem_coordHyperplane_iff u d).mpr (by simp [u]), hx.2⟩
      ⟨(tetraEdgePoint24_mem_coordHyperplane_iff u e).mpr (by simp [u]), hy.2⟩
      ⟨(tetraEdgePoint34_mem_coordHyperplane_iff u f).mpr (by
          simp only [u, Matrix.cons_val_two, Matrix.cons_val_three, ← hdf_eq]; ext; simp), hz.2⟩
      ⟨x, trivial, rfl⟩ ⟨d, trivial, rfl⟩ ⟨e, trivial, rfl⟩ ⟨f, trivial, rfl⟩

end BalancedQuasiArcIsWeakCap

end Papers.arxiv_2608_19550
