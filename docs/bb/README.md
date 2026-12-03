# Belfiore–Bennequin en Lean: una lectura de principio a fin

Jorge Navani Bautista Serrano. Diciembre de 2026.

*Topos and Stacks of Deep Neural Networks*, de Jean-Claude Belfiore y Daniel Bennequin (**BB**, arXiv:2106.14587v3,
2022), propone leer una red neuronal profunda con las herramientas de la geometría de Grothendieck: un topos para
cada arquitectura, pilas para las invariancias, teorías y su información semántica. Son 139 páginas, con cinco
capítulos y cinco apéndices, más la bibliografía.

Este texto las recorre en orden. Para cada parte dice, en lenguaje llano, qué afirman BB, y luego qué hay de ello en
Lean: el nombre de la declaración que lo demuestra, a veces el enunciado mismo, y qué tan fiel es esa versión. Cuando
la formalización encontró que algo no es cierto tal como está escrito, lo dice y da el contraejemplo.

| Capítulo | BB | Archivos de Lean |
|---|---|---|
| [1. Arquitecturas](cap1.md) | pp. 8–19 | `ToposIA/`: `Site`, `Functioning`, `Errata`, `Backprop`, `NetGeneration`; `BB/Flow.lean`, `BB/Sheafification.lean` |
| [2. Pilas](cap2.md) | pp. 20–44 | `ToposIA/Invariance.lean`, `ToposIA/SemanticFunctioning.lean`; `BB/`: `Classifier`, `StackLogic`, `Fibrations`, `Induction`, `Lurie`, `Reedy`, `ReedyModel`, `Groupoid*` |
| [3. Dinámica y homología](cap3.md) | pp. 45–94 | `ToposIA/SemanticFunctioning.lean`, `ToposIA/Graded.lean`; `BB/`: `CatManifold`, `Semantic`, `Propagation`, `InfoCohomology` |
| [4 y 5. Memorias; una 3-categoría](cap4.md) | pp. 94–120 | `BB/`: `Cusp`, `Stability`, `Braid`, `Center` |
| [Apéndices A–E](apendices.md) | pp. 120–139 | `BB/`: `OmegaSet`, `FourmanScott`, `Spectrum`, `Lewis*`, `Glue`, `Induction`, `Chains`, `Linear` |

## Cómo leerlo

**Dos bibliotecas.** El núcleo, `ToposIA/`, contiene el capítulo 1 completo, el caso de los grupos de §2.1 y todo lo
que BB dicen sobre una red **con datos**: una red concreta, con pesos y un conjunto finito de muestras. Es la base
del seminario ([GUIA.md](../GUIA.md)). La biblioteca `BB/` contiene el resto: pilas, clasificadores, categorías de
modelos, tipos de Martin-Löf, la homología de la información, la cúspide de las LSTM y los apéndices. Las dos se
verifican igual: compilan sin avisos con los linters de Mathlib, sin `sorry` ni axiomas nuevos, y con los enunciados
congelados.

**El índice por numeración.** `BB/Paper.lean` da a cada resultado de BB un nombre que sigue su numeración: el Lema 2.5
es `BB.lemma_2_5`, la errata de la Prop 2.1 es `BB.prop_2_1_false`. Cada nombre es un alias de la declaración que lo
demuestra. Los alias de las erratas terminan en false, como `BB.prop_2_1_false`, y demuestran la negación de lo
que BB escriben.

**Qué tan fiel.** Cada resultado lleva una de estas marcas:

* **Demostrado**: el enunciado tal cual.
* **En un modelo**: el enunciado en un modelo explícito, por ejemplo grupoides en lugar de categorías.
* **Caso particular**: una parte del enunciado.
* **Errata**: el enunciado, tal como está escrito, es falso; Lean demuestra un contraejemplo.
* **Falta una hipótesis**: el enunciado necesita algo que BB no piden, y Lean muestra que hace falta.
* **Corregido**: una versión verdadera del enunciado.
* **No formalizado**: no está en Lean, y se dice por qué.

**Las páginas** son las impresas en el artículo. En el visor del PDF, cada página es una más.

**Las citas.** Cada bloque de Lean de estos capítulos se compara, en cada verificación, con la declaración del mismo
nombre en `ToposIA/` o en `BB/` (`scripts/check_docs.py`), y cada nombre citado existe (`scripts/check_names.py`). Si un
enunciado cambia, la verificación falla hasta que este texto se actualice.

**Notación.** La de [NOTACION.md](../NOTACION.md). Dos avisos. En BB, Ω es el clasificador de subobjetos; aquí es el
espacio de muestras. Y en el orden del poset X, **arriba sabe más**: si `x ≤ y`, lo que ve `x` se calcula a partir de
lo que ve `y`.

## Lo que BB dicen que son sus resultados

BB enumeran sus resultados principales en la p. 5. Este es su estado:

| Resultado | Qué dice | Estado |
|---|---|---|
| Thms 1.1 y 1.2 | el topos de una red y la forma de su poset | el Thm 1.2, demostrado en su lectura correcta, con dos erratas; el Thm 1.1 no es un enunciado preciso, y está demostrado en una lectura |
| Thm 2.1 | si los funtores de transición son fibraciones, la lógica circula entre capas | demostrado para los clasificadores de una pila, con dos precisiones sobre su alcance; también sobre datos |
| Thms 2.2 y 2.3 | los objetos fibrantes de la categoría de modelos de una red; una teoría de tipos de Martin-Löf | el Thm 2.2, demostrado, con dos erratas en su versión relativa; el Thm 2.3, en el modelo de los grupoides |
| §3.4–3.5 | la información semántica, por homología y por homotopía | la aciclicidad de la cohomología y la ecuación de Shannon, en modelos; una errata, una hipótesis faltante y la imposibilidad de la concavidad estricta |
| Thm 4.1 | la dinámica de una celda de memoria | su contenido en una variable: la cúspide y el teorema de Whitney |

Además, la idea que el seminario toma de BB, el **funcionamiento semántico** de §2.3, que BB dejan sin teoremas, está
demostrada sobre datos (capítulos 2 y 3).

## Lo que no está

* El capítulo 5 y §4.5 son programas de investigación, sin enunciados precisos.
* La sintaxis de la teoría de tipos y su interpretación en el Thm 2.3.
* La teoría de los despliegues universales (Whitney, Thom, Malgrange, Mather) que sostiene el Thm 4.1.
* La versión de las pilas con `Cat` en lugar de grupoides.

Cada capítulo dice, en su lugar, qué falta y por qué.

Una revisión de todo el texto por especialidad, con lo que encontró y cómo se corrigió, está en
[historia/REVISION_EXPERTOS.md](../historia/REVISION_EXPERTOS.md).
