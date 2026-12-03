/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Examples.XorNet

/-!
# Sesión 1, en vivo: ¿qué sabe cada capa de `xn`?

Este archivo se abre en el editor durante la sesión y se recorre de arriba abajo. Cada `#check` y
cada `#eval` muestra su resultado en el panel de Lean (*infoview*). Las notas de la sesión están en
`Seminario/Sesion01/NOTAS.md`.

1. La red `xn` y su paso hacia adelante, escrito a mano y comparado con el de la biblioteca.
2. El **lema de la capa**: en una capa, decidir `P` es que la actividad separe `P` de `¬P`. Se usa
   en los ejercicios.
3. Dos cálculos: la capa del dato decide `P` y la fusión `d xor n` no.
4. Los teoremas de la sesión, tal como están en la biblioteca.
-/

-- Los `#check` y los `#eval` son el propósito de este archivo.
set_option linter.hashCommand false

namespace Seminario

open Γ

/-- **El lema de la capa.** En una capa `b`, decidir `P` es que dos muestras a distintos lados de
`P` produzcan actividades distintas en `b`. Es `decided_iff_separates` más `states_layer`: el estado
de una capa es su actividad. -/
theorem decided_layer_iff {G : Γ} {Ω : Type*} (N : Net G Ω) (b : G.V) (P : Set Ω) :
    Decided N (lpt b) P ↔ ∀ ω ω', ω ∈ P → ω' ∉ P → val (run N ω) b ≠ val (run N ω') b := by
  have key (ω ω' : Ω) :
      obs N (lpt b) ω = obs N (lpt b) ω' ↔ val (run N ω) b = val (run N ω') b :=
    states_layer N b ω ω'
  simp only [decided_iff_separates, ne_eq, key]

namespace Sesion01

open XorNet

/-! ## 1. La red y su paso hacia adelante -/

#check xn
#check (net : Net xn (Bool × Bool))

/-- El paso hacia adelante de `xn`, escrito a mano: `(d, n) ↦ (d, n, d xor n, d)`. -/
def pasoAMano (ω : Bool × Bool) : Fin 4 → Bool := ![ω.1, ω.2, xor ω.1 ω.2, ω.1]

/-- El paso hacia adelante de la biblioteca es el escrito a mano. -/
theorem run_eq_pasoAMano (ω : Bool × Bool) (b : Fin 4) : val (run net ω) b = pasoAMano ω b := by
  fin_cases b
  · simpa [pasoAMano] using run_0 ω
  · simpa [pasoAMano] using run_1 ω
  · simpa [pasoAMano] using run_2 ω
  · simpa [pasoAMano] using run_3 ω

/-- Las cuatro muestras `(d, n)`. -/
def muestras : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

-- La actividad de cada capa en cada muestra: una fila por capa, una columna por muestra.
#eval (List.finRange 4).map fun b => (b, muestras.map (pasoAMano · b))

/-! ## 2. Decidir -/

#check @Decided
#check @decided_iff_separates
#check @decided_layer_iff

/-- La capa del dato decide `P`: si dos muestras dan la misma actividad en la capa 0, tienen el
mismo dato. -/
example : Decided net (lpt 0) P := by
  rw [decided_layer_iff]
  intro ω ω' hω hω' e
  rw [run_0, run_0] at e
  exact hω' (show ω'.1 = true by rw [← e]; exact hω)

/-- La fusión `d xor n` no decide `P`: las muestras `(1, 1)` y `(0, 0)` dan la misma actividad. -/
example : ¬ Decided net (lpt 2) P := by
  rw [decided_layer_iff]
  intro h
  exact h (true, true) (false, false) rfl (by simp [P]) (by rw [run_2, run_2]; rfl)

/-! ## 3. Los teoremas de la sesión -/

-- La tang distingue las cuatro muestras; por eso decide todo.
#check @XorNet.tang_injective
#check @decided_of_injective
#check @XorNet.decided_tang
#check @XorNet.nonvacuous
#check @XorNet.merge_destroys_information
#check @XorNet.synergy

end Sesion01

end Seminario
