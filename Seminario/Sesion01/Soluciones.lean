/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import Seminario.Sesion01.Demo

/-!
# Sesión 1: soluciones

Las soluciones de `Seminario/Sesion01/Ejercicios.lean`, con los mismos enunciados
(`scripts/check_seminar.py` lo comprueba). Compilan sin `sorry` dentro de `scripts/verify.sh`.
-/

namespace Seminario.Sesion01.Soluciones

open Γ Γ.XorNet

/-- Ejercicio 1. **Lo que ve una capa.** La actividad de la fusión en la muestra `(1, 1)`. -/
theorem ejercicio_1 : val (run net (true, true)) 2 = false := by
  simp [run_2]

/-- Ejercicio 2a. **Estados de la fusión.** Las muestras `(0, 0)` y `(1, 1)` están en el mismo
estado de la capa 2… -/
theorem ejercicio_2a : states net (lpt 2) (false, false) (true, true) := by
  simp [states_layer, run_2]

/-- Ejercicio 2b. …y las muestras `(0, 0)` y `(1, 0)` no. -/
theorem ejercicio_2b : ¬ states net (lpt 2) (false, false) (true, false) := by
  simp [states_layer, run_2]

/-- Ejercicio 3. **El ruido no decide el dato.** Pista: el lema de la capa y `run_1`. -/
theorem ejercicio_3 : ¬ Decided net (lpt 1) P := by
  rw [decided_layer_iff]
  intro h
  exact h (true, false) (false, false) rfl (by simp [P]) (by simp [run_1])

/-- Ejercicio 4. **La copia decide el dato.** Pista: imita el primer ejemplo de `Demo.lean`, con
`run_3` en lugar de `run_0`. -/
theorem ejercicio_4 : Decided net (lpt 3) P := by
  rw [decided_layer_iff]
  intro ω ω' hω hω' e
  rw [run_3, run_3] at e
  exact hω' (show ω'.1 = true by rw [← e]; exact hω)

/-- Ejercicio 5. **La fusión decide `Q`** (`Q` = «`d xor n` es verdadero»). -/
theorem ejercicio_5 : Decided net (lpt 2) Q := by
  rw [decided_layer_iff]
  intro ω ω' hω hω' e
  rw [run_2, run_2] at e
  exact hω' (show xor ω'.1 ω'.2 = true by rw [← e]; exact hω)

/-- Ejercicio 6. **Decidir sube.** Deduce del ejercicio 5 que la tang decide `Q`, sin usar
`decided_tang`. Pista: `decided_mono` y `lpt_le_tang`. -/
theorem ejercicio_6 : Decided net (tang conv_two) Q := by
  exact decided_mono net (lpt_le_tang conv_two) ejercicio_5

/-- Ejercicio 7. **Reto.** La copia sabe exactamente lo mismo que el dato: sus estados son los
mismos. Pista: `ext ω ω'`, y después `states_layer`, `run_0` y `run_3`. -/
theorem ejercicio_7 : states net (lpt 3) = states net (lpt 0) := by
  ext ω ω'
  rw [states_layer, states_layer, run_3, run_3, run_0, run_0]

end Seminario.Sesion01.Soluciones
