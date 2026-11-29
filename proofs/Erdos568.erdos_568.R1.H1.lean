import OMAReductions.R_Erdos568_erdos_568_R1
import Mathlib

-- Step Erdos568.erdos_568.R1.H1: hypothesis H1 of reduction Erdos568.erdos_568.R1
-- Credit: @Ultimate-Truth-Seeker
-- The finite Ramsey theorem below (RamseyProperty, ramseyProperty_exists and helpers) is copied
-- from the merged proof proofs/Erdos1014.erdos_1014.variants.upper_bound.lean.

open Filter
open Finset

namespace OMA568H1

namespace SimpleGraph

theorem IndepSetFree.comap {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} {n : ℕ}
    (f : H ↪g G) : G.IndepSetFree n → H.IndepSetFree n := by
  intro h
  rw [← _root_.SimpleGraph.cliqueFree_compl] at h ⊢
  exact _root_.SimpleGraph.CliqueFree.comap
    (((_root_.SimpleGraph.Embedding.complEquiv (G := H) (H := G)).toFun f).isContained) h

end SimpleGraph

/--
The Ramsey property on `n` vertices: every finite simple graph on `n` vertices contains
either a `k`-clique or an independent set of size `l`.
-/
def RamseyProperty (k l n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ G.IndepSetFree l)

lemma ramseyProperty_of_card {k l n : ℕ} {α : Type*} [Fintype α]
    (hcard : Fintype.card α = n) (hprop : RamseyProperty k l n) :
    ∀ G : SimpleGraph α, ¬ (G.CliqueFree k ∧ G.IndepSetFree l) := by
  intro G hbad
  let H : SimpleGraph (Fin n) := G.overFin hcard
  let e : G ≃g H := SimpleGraph.overFinIso (G := G) hcard
  have hcf : H.CliqueFree k := SimpleGraph.CliqueFree.comap e.symm.toEmbedding.isContained hbad.1
  have hcfCompl : Hᶜ.CliqueFree l := by
    have hGCompl : Gᶜ.CliqueFree l := by
      simpa [SimpleGraph.cliqueFree_compl] using hbad.2
    exact SimpleGraph.CliqueFree.comap
      (((SimpleGraph.Embedding.complEquiv (G := H) (H := G)).toFun e.symm.toEmbedding).isContained) hGCompl
  have hif : H.IndepSetFree l := by
    simpa [SimpleGraph.cliqueFree_compl] using hcfCompl
  exact hprop H ⟨hcf, hif⟩

lemma ramseyProperty_mono {k l n m : ℕ} (hnm : n ≤ m) :
    RamseyProperty k l n → RamseyProperty k l m := by
  intro h G hbad
  let f : Fin n ↪ Fin m := Fin.castLEEmb hnm
  have hcf : (G.comap f).CliqueFree k :=
    SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap f G).isContained hbad.1
  have hif : (G.comap f).IndepSetFree l :=
    SimpleGraph.IndepSetFree.comap (SimpleGraph.Embedding.comap f G) hbad.2
  exact h (G.comap f) ⟨hcf, hif⟩

/--
Finite Ramsey's theorem, packaged as the existence of a size satisfying `RamseyProperty`.

This is the only remaining foundational gap in the definition layer.
-/
theorem ramseyProperty_exists (k l : ℕ) : ∃ n, RamseyProperty k l n := by
  revert l
  induction k with
  | zero =>
      intro l
      refine ⟨0, ?_⟩
      intro G hbad
      simpa using hbad.1
  | succ k ih =>
      intro l
      induction l with
      | zero =>
          refine ⟨0, ?_⟩
          intro G hbad
          exact hbad.2 ∅ (by simp [SimpleGraph.isNIndepSet_iff])
      | succ l ihl =>
          rcases ih (l + 1) with ⟨m, hm⟩
          rcases ihl with ⟨n, hn⟩
          refine ⟨m + n + 1, ?_⟩
          intro G hbad
          classical
          let v : Fin (m + n + 1) := 0
          by_cases hdeg : m ≤ G.degree v
          · let H : SimpleGraph (G.neighborSet v) := G.induce (G.neighborSet v)
            have hprop : RamseyProperty k (l + 1) (G.degree v) := ramseyProperty_mono hdeg hm
            have hcf : H.CliqueFree k := by
              intro t ht
              let t' : Finset (Fin (m + n + 1)) :=
                Finset.map ⟨Subtype.val, Subtype.val_injective⟩ t
              have htInd :
                  (((⊤ : SimpleGraph.Subgraph G).induce (G.neighborSet v)).coe).IsNClique k t := by
                simpa [H, SimpleGraph.induce_eq_coe_induce_top, SimpleGraph.Subgraph.induce] using ht
              have ht' : G.IsNClique k t' := by
                simpa [H, t'] using
                  (SimpleGraph.IsNClique.of_induce
                    (S := (⊤ : SimpleGraph.Subgraph G)) (F := G.neighborSet v) (cc := htInd))
              have hvt : ∀ b ∈ t', G.Adj v b := by
                intro b hb
                rcases Finset.mem_map.mp hb with ⟨x, hx, rfl⟩
                exact x.property
              exact hbad.1 _ (ht'.insert hvt)
            have hif : H.IndepSetFree (l + 1) := by
              exact SimpleGraph.IndepSetFree.comap
                (SimpleGraph.Embedding.induce (G := G) (s := G.neighborSet v)) hbad.2
            exact ramseyProperty_of_card (G.card_neighborSet_eq_degree v) hprop H ⟨hcf, hif⟩
          · let H : SimpleGraph (Gᶜ.neighborSet v) := G.induce (Gᶜ.neighborSet v)
            have hcompdeg : n ≤ Gᶜ.degree v := by
              rw [G.degree_compl (v := v), Fintype.card_fin]
              omega
            have hprop : RamseyProperty (k + 1) l (Gᶜ.degree v) :=
              ramseyProperty_mono hcompdeg hn
            have hcf : H.CliqueFree (k + 1) := by
              exact SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.induce (G := G) (s := Gᶜ.neighborSet v)).isContained hbad.1
            have hif : H.IndepSetFree l := by
              intro t ht
              let t' : Finset (Fin (m + n + 1)) :=
                Finset.map ⟨Subtype.val, Subtype.val_injective⟩ t
              have htInd :
                  (((⊤ : SimpleGraph.Subgraph G).induce
                    (Gᶜ.neighborSet v)).coe).IsNIndepSet l t := by
                simpa [H, SimpleGraph.induce_eq_coe_induce_top, SimpleGraph.Subgraph.induce] using ht
              have ht' : G.IsNIndepSet l t' := by
                simpa [H, t'] using
                  (SimpleGraph.isNIndepSet_induce
                    (G := G) (F := Gᶜ.neighborSet v) (s := t) (n := l)).1 htInd
              have ht'compl : Gᶜ.IsNClique l t' := by
                simpa using ht'
              have hvt : ∀ b ∈ t', Gᶜ.Adj v b := by
                intro b hb
                rcases Finset.mem_map.mp hb with ⟨x, hx, rfl⟩
                exact x.property
              have ht'' : G.IsNIndepSet (l + 1) (insert v t') := by
                simpa using ht'compl.insert hvt
              exact hbad.2 _ ht''
            exact ramseyProperty_of_card (Gᶜ.card_neighborSet_eq_degree v) hprop H ⟨hcf, hif⟩


theorem contained_iff {α W : Type*} (G : _root_.SimpleGraph α) (C : _root_.SimpleGraph W) :
    G.IsContained C ↔
      ∃ f : α → W, Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v) := by
  constructor
  · rintro ⟨φ⟩
    exact ⟨φ.toHom, φ.injective, fun u v h => φ.toHom.map_adj h⟩
  · rintro ⟨f, hf, hadj⟩
    exact ⟨⟨⟨f, fun {u v} h => hadj u v h⟩, hf⟩⟩

theorem contained_compl_iff {β W : Type*} (H : _root_.SimpleGraph β) (C : _root_.SimpleGraph W) :
    H.IsContained Cᶜ ↔
      ∃ g : β → W, Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v) := by
  rw [contained_iff]
  constructor
  · rintro ⟨g, hg, h⟩
    refine ⟨g, hg, fun u v huv => ?_⟩
    have h' := h u v huv
    rw [_root_.SimpleGraph.compl_adj] at h'
    exact h'.2
  · rintro ⟨g, hg, h⟩
    refine ⟨g, hg, fun u v huv => ?_⟩
    rw [_root_.SimpleGraph.compl_adj]
    exact ⟨hg.ne huv.ne, h u v huv⟩

/-- The Ramsey property behind `graphRamsey`. -/
def RS {α β : Type*} (G : _root_.SimpleGraph α) (H : _root_.SimpleGraph β) (N : ℕ) : Prop :=
  ∀ C : _root_.SimpleGraph (Fin N), G.IsContained C ∨ H.IsContained Cᶜ

theorem rs_mono {α β : Type*} {G : _root_.SimpleGraph α} {H : _root_.SimpleGraph β} {N M : ℕ}
    (hNM : N ≤ M) (h : RS G H N) : RS G H M := by
  intro C
  let f : Fin N ↪ Fin M := Fin.castLEEmb hNM
  rcases h (C.comap f) with h1 | h1
  · left
    obtain ⟨g, hg, hadj⟩ := (contained_iff G _).1 h1
    exact (contained_iff G C).2 ⟨f ∘ g, f.injective.comp hg, fun u v huv => by
      simpa using hadj u v huv⟩
  · right
    obtain ⟨g, hg, hadj⟩ := (contained_compl_iff H _).1 h1
    exact (contained_compl_iff H C).2 ⟨f ∘ g, f.injective.comp hg, fun u v huv => by
      simpa using hadj u v huv⟩

theorem top_contained (α : Type*) [Fintype α] (G : _root_.SimpleGraph α) :
    G.IsContained (_root_.SimpleGraph.completeGraph (Fin (Fintype.card α))) := by
  refine (contained_iff G _).2 ⟨Fintype.equivFin α, (Fintype.equivFin α).injective,
    fun u v huv => ?_⟩
  simpa using (Fintype.equivFin α).injective.ne huv.ne

theorem rs_exists {α β : Type*} [Fintype α] [Fintype β] (G : _root_.SimpleGraph α)
    (H : _root_.SimpleGraph β) : ∃ N, RS G H N := by
  obtain ⟨N, hN⟩ := ramseyProperty_exists (Fintype.card α) (Fintype.card β)
  refine ⟨N, fun C => ?_⟩
  by_contra hcon
  rw [not_or] at hcon
  apply hN C
  constructor
  · by_contra hc
    rw [_root_.SimpleGraph.not_cliqueFree_iff_top_isContained] at hc
    exact hcon.1 ((top_contained α G).trans hc)
  · rw [← _root_.SimpleGraph.cliqueFree_compl]
    by_contra hc
    rw [_root_.SimpleGraph.not_cliqueFree_iff_top_isContained] at hc
    exact hcon.2 ((top_contained β H).trans hc)

theorem rs_of_le {α β : Type*} [Fintype α] [Fintype β] {G : _root_.SimpleGraph α}
    {H : _root_.SimpleGraph β} {N : ℕ} (h : _root_.SimpleGraph.graphRamsey G H ≤ N) :
    RS G H N := by
  have hmem : _root_.SimpleGraph.graphRamsey G H ∈ {n : ℕ | RS G H n} :=
    Nat.sInf_mem (rs_exists G H)
  exact rs_mono h hmem

theorem graphRamsey_le {α β : Type*} [Fintype α] [Fintype β] {G : _root_.SimpleGraph α}
    {H : _root_.SimpleGraph β} {N : ℕ} (h : RS G H N) :
    _root_.SimpleGraph.graphRamsey G H ≤ N :=
  Nat.sInf_le (s := {n : ℕ | RS G H n}) h

theorem filter_card_le {n : ℕ} (H : _root_.SimpleGraph (Fin n))
    (inst : DecidablePred fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2) :
    (@Finset.filter _ (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2) inst
      Finset.univ).card ≤ H.edgeSet.ncard := by
  classical
  rw [← _root_.SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  apply Finset.card_le_card_of_injOn (fun p : Fin n × Fin n => s(p.1, p.2))
  · intro p hp
    have hp' := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    rw [Finset.mem_coe, _root_.SimpleGraph.mem_edgeFinset, _root_.SimpleGraph.mem_edgeSet]
    exact hp'.2
  · intro p hp q hq hpq
    have hp' := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    have hq' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
    rcases Sym2.eq_iff.1 hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have := hp'.1
      have := hq'.1
      rw [h1, h2] at hp'
      exact absurd (lt_trans hp'.1 hq'.1) (lt_irrefl _)

theorem solution_main : OMA.R_Erdos568_erdos_568_R1.H1 := by
  intro h2 V _ G hyp1 hyp2
  obtain ⟨c₁, hc₁, hT⟩ := hyp1
  obtain ⟨c₂, hc₂, hK⟩ := hyp2
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : _root_.SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  have toG' : ∀ {W : Type} (C : _root_.SimpleGraph W), G.IsContained C →
      ∃ f : Fin (Fintype.card V) → W, Function.Injective f ∧
        ∀ u v, G'.Adj u v → C.Adj (f u) (f v) := by
    intro W C hC
    obtain ⟨f, hf, hadj⟩ := (contained_iff G C).1 hC
    exact ⟨f ∘ e.symm, hf.comp e.symm.injective, fun u v huv => hadj _ _ huv⟩
  have ofG' : ∀ {W : Type} (C : _root_.SimpleGraph W),
      (∃ f : Fin (Fintype.card V) → W, Function.Injective f ∧
        ∀ u v, G'.Adj u v → C.Adj (f u) (f v)) → G.IsContained C := by
    intro W C hf'
    obtain ⟨f, hf, hadj⟩ := hf'
    refine (contained_iff G C).2 ⟨f ∘ e, hf.comp e.injective, fun u v huv => hadj (e u) (e v) ?_⟩
    simpa [G'] using huv
  have A1 : ∀ (n : ℕ) (T : _root_.SimpleGraph (Fin n)), T.IsTree →
      ∀ C : _root_.SimpleGraph (Fin (max 1 ⌈c₁⌉₊ * n)),
        (∃ f : Fin (Fintype.card V) → Fin (max 1 ⌈c₁⌉₊ * n), Function.Injective f ∧
          ∀ u v, G'.Adj u v → C.Adj (f u) (f v)) ∨
        (∃ g : Fin n → Fin (max 1 ⌈c₁⌉₊ * n), Function.Injective g ∧
          ∀ u v, T.Adj u v → ¬ C.Adj (g u) (g v)) := by
    intro n T hTr C
    have hle : _root_.SimpleGraph.graphRamsey G T ≤ max 1 ⌈c₁⌉₊ * n := by
      have h1 := hT n T hTr
      have h2 : c₁ * n ≤ ((max 1 ⌈c₁⌉₊ * n : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
        exact le_trans (Nat.le_ceil c₁) (by exact_mod_cast le_max_right 1 ⌈c₁⌉₊)
      exact_mod_cast h1.trans h2
    rcases rs_of_le hle C with h | h
    · exact Or.inl (toG' C h)
    · exact Or.inr ((contained_compl_iff T C).1 h)
  have A2 : ∀ (n : ℕ) (C : _root_.SimpleGraph (Fin (max 1 ⌈c₂⌉₊ * n ^ 2))),
      (∃ f : Fin (Fintype.card V) → Fin (max 1 ⌈c₂⌉₊ * n ^ 2), Function.Injective f ∧
        ∀ u v, G'.Adj u v → C.Adj (f u) (f v)) ∨
      (∃ S : Finset (Fin (max 1 ⌈c₂⌉₊ * n ^ 2)), S.card = n ∧
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ C.Adj u v) := by
    intro n C
    have hle : _root_.SimpleGraph.graphRamsey G (_root_.SimpleGraph.completeGraph (Fin n)) ≤
        max 1 ⌈c₂⌉₊ * n ^ 2 := by
      have h1 := hK n
      have h2 : c₂ * (n : ℝ) ^ 2 ≤ ((max 1 ⌈c₂⌉₊ * n ^ 2 : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (Nat.le_ceil c₂) (by exact_mod_cast le_max_right 1 ⌈c₂⌉₊)
      exact_mod_cast h1.trans h2
    rcases rs_of_le hle C with h | h
    · exact Or.inl (toG' C h)
    · right
      obtain ⟨g, hg, hadj⟩ := (contained_compl_iff _ C).1 h
      refine ⟨Finset.univ.image g, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
      · intro u hu v hv huv
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hu
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hv
        apply hadj a b
        have hab : a ≠ b := fun hab => huv (by rw [hab])
        simpa using hab
  obtain ⟨C₀, hC₀, hmain⟩ := h2 (Fintype.card V) G' ⟨max 1 ⌈c₁⌉₊, le_max_left _ _, A1⟩
    ⟨max 1 ⌈c₂⌉₊, le_max_left _ _, A2⟩
  refine ⟨(C₀ : ℝ), Nat.cast_pos.2 (by omega), ?_⟩
  intro n H _ hdeg
  have hnb : ∀ v : Fin n, ∃ w : Fin n, H.Adj v w := fun v =>
    (H.degree_pos_iff_exists_adj v).1 (hdeg v)
  have key : ∀ m : ℕ, (∀ C : _root_.SimpleGraph (Fin (C₀ * m)),
      (∃ f : Fin (Fintype.card V) → Fin (C₀ * m), Function.Injective f ∧
        ∀ u v, G'.Adj u v → C.Adj (f u) (f v)) ∨
      (∃ g : Fin n → Fin (C₀ * m), Function.Injective g ∧
        ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))) → m ≤ H.edgeSet.ncard →
      (_root_.SimpleGraph.graphRamsey G H : ℝ) ≤ (C₀ : ℝ) * H.edgeSet.ncard := by
    intro m hR hm
    have hRS : RS G H (C₀ * m) := by
      intro C
      rcases hR C with h | h
      · exact Or.inl (ofG' C h)
      · exact Or.inr ((contained_compl_iff H C).2 h)
    have hle := graphRamsey_le hRS
    have hle' : _root_.SimpleGraph.graphRamsey G H ≤ C₀ * H.edgeSet.ncard :=
      le_trans hle (Nat.mul_le_mul_left _ hm)
    exact_mod_cast hle'
  exact key _ (hmain n H hnb) (filter_card_le H _)

end OMA568H1

theorem OMA.solution : OMA.R_Erdos568_erdos_568_R1.H1 := OMA568H1.solution_main
