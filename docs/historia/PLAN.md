# Plan v2: que el topos trabaje

Jorge Navani Bautista Serrano. 2 de diciembre de 2026.

Punto de partida: la revisión hostil (`ANALISIS.md` §5). Se reconstruye desde la base, `Site` y `Functioning`
(que sobrevivieron a la revisión), y cada capa nueva tiene que responder a una crítica concreta. Criterio de
terminado: `./build.sh` en verde, ningún docstring que afirme algo no demostrado y un ejemplo que muestre que los
teoremas no son vacíos.

| Fase | Crítica que responde | Entregable Lean | Criterio |
|---|---|---|---|
| F0 | errores factuales | docstrings de `Errata`/`ANALISIS` (la red `res` es `0→1→2→3, 1→3`, puntas 1 y 2) | revisión línea por línea |
| F1 | "el contraejemplo del producto no está formalizado" | `product_not_functorial` (en `Errata`): en el orden parcial, el producto de BB en la tang obliga a `proj₂ = f ∘ proj₁`; con `Bool` es falso | teorema sin hipótesis ocultas |
| F2 | "el topos no se usa" | `Gluing`: en cada tang, **los estados de la tang son el ínfimo de los estados de sus puntas** (la cubierta de `J` en `A★`), y la entropía en la fusión obedece la regla de la cadena de las puntas | usa las bifurcaciones y la cubierta de `J`; falso para un punto arbitrario |
| F3 | "la lógica es externa" | `Internal`: subfuntores `D` (imagen de los datos) ⊆ `X^w`, `D_P` y `M_P = D_P ⊓ D_¬P` (estados mezclados). Valores de verdad: `Subfunctor (⊤) ≃o LowerSet X`. **El soporte de `M_P` es `undecided P`** | `undecided` deja de ser una analogía |
| F4 | "con activaciones reales todo es vacío" | `Examples`: (i) una red concreta donde una capa decide y otra no, con entropía estrictamente menor; (ii) **ruido como entrada**: una capa `dato xor ruido` no decide nada y tiene información mutua 0 con el dato | teoremas con números concretos |
| F5 | "la simetría es degenerada" | `Symmetry`: red **equivariante** (capas que conmutan con la acción de `H`) ⇒ `run (h•ω) = h • run ω`, los estados son invariantes y lo decidido es estable bajo `H` | sin suponer entradas invariantes |
| F6 | "la pérdida no es diferenciable" | `Learning`: `semP` es `C^∞` en los átomos; átomos suaves `Σ k(ω,c)` a partir de asignaciones suaves; coinciden con los conteos en asignaciones duras; la pérdida es `C^∞` en los parámetros si `k` lo es | `ContDiff` demostrado |
| F7 | "conjunción de lemas", "módulos sueltos" | `Main` reescrito alrededor de F2/F3; se quita `VJP` (no conecta con `obs`); `ANALISIS.md` y `README.md` reescritos desde cero; `build.sh` | todo compila, auditoría de axiomas |

Fuera de alcance, y declarado así en `ANALISIS.md`:
* la mitad difícil de Vigneaux (`H¹` generado por `H`);
* el caso continuo;
* la convergencia del entrenamiento;
* redes estocásticas generales (aquí el ruido entra como una entrada más, que es el modelo estándar).

## Estado (2 de diciembre de 2026)

F0–F7 terminadas. Una variación respecto al plan: además se demostró la **sinergia** en el ejemplo
(`XorNet.synergy`), porque `Gluing` la afirmaba. Lo que quedó fuera está en `ANALISIS.md` §5.

## Estado final de los huecos (2 de diciembre de 2026)

Cerrados después de v2:
* la gavilla en `A★` (`Star`);
* el recíproco del puente (`Bridge`);
* los números (`Examples`);
* la pérdida desde los pesos (`Trainable`).

Quedan fuera de alcance:
* `Ω` infinito;
* la convergencia del entrenamiento;
* la mitad difícil de Vigneaux;
* el límite softmax → asignación dura.
