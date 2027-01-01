-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.DirichletEnergy

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace EnergyProof
variable {n : ℕ} {S : Flow n} {Q : Field n → ℝ≥0∞}

private lemma antitone_iSup_add {u v : ℝ → ℝ≥0∞}
    (hu : AntitoneOn u (Ioc (0 : ℝ) 1))
    (hv : AntitoneOn v (Ioc (0 : ℝ) 1)) :
    (⨆ ε : Ioc (0 : ℝ) 1, u ε.val) +
      (⨆ ε : Ioc (0 : ℝ) 1, v ε.val) =
      ⨆ ε : Ioc (0 : ℝ) 1, u ε.val + v ε.val := by
  letI : Nonempty (Ioc (0 : ℝ) 1) := ⟨⟨1, zero_lt_one, le_rfl⟩⟩
  apply le_antisymm
  · rw [ENNReal.iSup_add]
    refine iSup_le fun i => ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun j => ?_
    let k : Ioc (0 : ℝ) 1 :=
      ⟨min i.val j.val, lt_min_iff.mpr ⟨i.property.1, j.property.1⟩,
        (min_le_left i.val j.val).trans i.property.2⟩
    refine le_iSup_of_le k (add_le_add ?_ ?_)
    · exact hu k.property i.property (min_le_left i.val j.val)
    · exact hv k.property j.property (min_le_right i.val j.val)
  · refine iSup_le fun i => add_le_add ?_ ?_
    · exact le_iSup (fun ε : Ioc (0 : ℝ) 1 => u ε.val) i
    · exact le_iSup (fun ε : Ioc (0 : ℝ) 1 => v ε.val) i

theorem supremum {A : ℝ → Field n → ℝ≥0∞}
    (ha : ∀ ε ∈ Ioc (0:ℝ) 1, DirichletEnergy (A ε))
    (eqn : ∀ f, MemLp f 2 (πN n) → AntitoneOn (fun ε => A ε f) (Ioc 0 1) ∧
      Q f = ⨆ ε : Ioc (0:ℝ) 1, A ε.val f) : DirichletEnergy Q := by
  have hle (ε : Ioc (0 : ℝ) 1) (f : Field n) (hf : MemLp f 2 (πN n)) :
      A ε.val f ≤ Q f := by
    rw [(eqn f hf).2]
    exact le_iSup (fun δ : Ioc (0 : ℝ) 1 => A δ.val f) ε
  have hadd (f g : Field n) (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n)) :
      Q f + Q g = ⨆ ε : Ioc (0 : ℝ) 1, A ε.val f + A ε.val g := by
    rw [(eqn f hf).2, (eqn g hg).2]
    exact antitone_iSup_add (eqn f hf).1 (eqn g hg).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f g hf hg h
    rw [(eqn g hg).2]
    refine iSup_le fun ε => ?_
    refine ((ha ε.val ε.property).lower f g hf hg h).trans ?_
    exact Filter.liminf_le_liminf
      (Filter.Eventually.of_forall fun k => hle ε (f k) (hf k))
  · letI : IsProbabilityMeasure (πN n) := gas_probability n
    have hone : MemLp (fun _ : Gas n => (1 : ℝ)) 2 (πN n) :=
      memLp_const (1 : ℝ)
    rw [(eqn _ hone).2]
    apply le_antisymm
    · exact iSup_le fun ε => (ha ε.val ε.property).constants.le
    · exact bot_le
  · intro f hf a
    rw [(eqn (a • f) (hf.const_smul a)).2, (eqn f hf).2, ENNReal.mul_iSup]
    exact iSup_congr fun ε => (ha ε.val ε.property).scale f hf a
  · intro f g hf hg
    rw [hadd (f + g) (f - g) (hf.add hg) (hf.sub hg),
      ← mul_add, hadd f g hf hg, ENNReal.mul_iSup]
    refine iSup_congr fun ε => ?_
    rw [(ha ε.val ε.property).parallelogram f g hf hg, mul_add]
  · intro f hf T hT hLip hcomp
    rw [(eqn (T ∘ f) hcomp).2]
    refine iSup_le fun ε => ?_
    exact ((ha ε.val ε.property).markov f hf T hT hLip hcomp).trans (hle ε f hf)

end EnergyProof

end Landau
