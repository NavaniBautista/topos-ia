# Revisión por especialidad: ¿tiene sentido de principio a fin?

3 de diciembre de 2026. Estado revisado: el commit `e734327`, con `VERIFY: ALL GREEN` y la mutación en 63 de 63.

**Qué se revisó.** Todo lo que lee una persona: README, RELATO, GUÍA, NOTACION, MAPA_BB, la lectura de BB en
`docs/bb` (capítulos 1–5 y apéndices) y la sesión 1 del seminario. Cada afirmación se cotejó con el enunciado en Lean
que cita y, cuando habla de BB, con el texto del artículo (arXiv:2106.14587v3, página impresa). Las cuentas se
rehicieron a mano.

**Cómo.** Diez especialidades, una a la vez. La revisión la hizo Claude (Opus 5.5) a pedido del autor, adoptando por
turnos el punto de vista de cada una. No sustituye la lectura de un especialista humano, que es la fase F10 del plan.

| Especialidad | Qué leyó con más cuidado |
|---|---|
| topos y categorías | el sitio, el orden X, el Thm 1.2, los topos de grupoides (docs/bb, capítulos 1 y 2; GUÍA, sesiones 2–4) |
| lógica | álgebras de Heyting, la negación, el Lema 3.2, el apéndice E; GUÍA §5.9 y sesión 6 |
| homotopía | categorías de modelos, los Thms 2.2–2.3, el modelo de grupoides (capítulo 2) |
| teoría de la información | Shannon, Vigneaux, Carnap y Bar-Hillel (capítulo 3; GUÍA, sesión 7) |
| geometría algebraica | espectros primos, Hochster, Ω-conjuntos, la Prop D.1 (apéndices) |
| grupos y singularidades | la cúspide, Whitney, el grupo de trenzas (capítulo 4) |
| aprendizaje automático | RELATO, la pérdida del signo, lo que se dice del entrenamiento (capítulo 2; GUÍA, sesión 9) |
| formalización en Lean | que cada enunciado citado diga lo que dice la prosa |
| pedagogía del seminario | el orden, la intuición antes de la fórmula, los nombres que confunden; la sesión 1 |
| edición en español | terminología (uso mexicano), acentos, coherencia entre documentos |

| Gravedad | Qué significa |
|---|---|
| **MAYOR** | una afirmación falsa tal como está escrita, o tan desactualizada que engaña sobre lo que está demostrado |
| **MENOR** | una imprecisión, una cifra o una página equivocada, un matiz que falta |

## Veredicto

**Las matemáticas aguantan.** Ningún teorema de Lean está mal: todos los hallazgos están en la prosa. Cinco son
mayores. Cuatro textos leían el Thm 1.2 como una igualdad. La introducción del capítulo 1 contaba mal sus erratas. Dos
pasajes decían que no estaba formalizado algo que ya lo está. Y una observación sobre la cohomología podía leerse
como si contradijera la sesión 7. Hay además trece hallazgos menores. Todos están corregidos. Uno de ellos pidió un
teorema nuevo en Lean, `XorNet.input_tip_not_extremal`.

## Hallazgos mayores

**1. El Thm 1.2 leído como una igualdad** (topos y categorías; pedagogía). La GUÍA (§2.2 y §6.4), el RELATO (§3) y
docs/bb/cap1.md (§1.6) decían, con palabras distintas, «arriba están las entradas y las tangs; abajo, las salidas y
las puntas». Lo que BB afirman en la p. 19, y lo que demuestra la biblioteca (`isMax_cases`, `isMin_cases`), es una
sola dirección: lo maximal es entrada o tang, y lo minimal es salida o punta. El recíproco falla, y el ejemplo ya
estaba en la sesión 1. En la red `xn`, la entrada 0 es punta de la fusión 2: queda debajo de la tang `A₂` y no es
maximal. Además alimenta a su copia 3, que queda debajo de ella, así que tampoco es minimal. La exageración era
nuestra, no de BB.

*Resolución.* Un teorema nuevo:

```lean
theorem input_tip_not_extremal :
    Input (G := xn) 0 ∧ Tip (G := xn) 0 ∧
      ¬ IsMax (lpt (G := xn) 0) ∧ ¬ IsMin (lpt (G := xn) 0)
```

Los textos dicen ahora «sólo puede haber», y el recíproco se enuncia donde vale: toda salida es minimal
(`output_isMin`), toda tang es maximal (`tang_isMax`) y toda entrada que no es punta es maximal (`input_isMax`). El
teorema está registrado en `CAMBIOS_DE_ENUNCIADOS.md` y citado en el MAPA_BB.

**2. Las erratas del capítulo 1** (topos y categorías). La introducción de docs/bb/cap1.md decía que la
formalización encontró cuatro frases falsas y que las cuatro se arreglan leyendo el sitio como un orden. En realidad
son cinco: la Prop 1.1 (i), las dos descripciones de §1.3 y las dos frases del Thm 1.2. Las cinco fallan por la
misma causa, que en el bloque residual dos puntas son comparables, pero leer el sitio como un orden sólo arregla la
primera. En el orden, las descripciones de §1.3 siguen fallando, y la biblioteca pone otros valores en la tang y en
la estrella. Las del Thm 1.2 se resuelven con la explicación que dan los propios BB en la p. 19.

*Resolución.* La introducción, reescrita.

**3. El «Teorema 1.1», «no formalizado»** (formalización). La GUÍA (§9.1 y el proyecto 9 de §10) decía que el
«Teorema 1.1» de BB no está formalizado. Desde que llegó la biblioteca `BB`, `BB.thm_1_1` demuestra una lectura: si
el funcionamiento se congela mientras se da el paso, el paso de gradiente es una transformación natural de la
pregavilla de los pesos.

*Resolución.* El recuadro lo dice, con enlace a docs/bb/cap1.md §1.4. El proyecto 9 pasa a ser el Teorema 1.1 sin
congelar: un ejemplo en que el paso, con las actividades recalculadas con todos los pesos, no es natural.

**4. Las pilas, «fuera»** (formalización; edición). La GUÍA (§8.3 y el proyecto 5 de §10) y NOTACION, en la
lectura de Antolín, decían que los *stacks* de BB §2–3 quedan fuera. Ya están en la biblioteca `BB`, aunque sin
datos: la lógica de las pilas, el Thm 2.1 y el Thm 3.1 para pilas de grupoides.

*Resolución.* Actualizado, con la palabra que usa docs/bb: *pilas*.

**5. ¿Es trivial la cohomología de la información?** (teoría de la información). docs/bb/cap3.md demuestra que la
cohomología de BB es acíclica «automáticamente»: todo monoide finito, conmutativo e idempotente tiene un elemento
absorbente. Leído solo, eso parecía decir que toda cohomología de la información es trivial, y chocaba con la GUÍA
§7.6, donde la clase de la entropía no es cero. No hay contradicción. Lo que vuelve acíclica a la de BB en global
es que el elemento absorbente `P` se transporta de un punto a otro (`prop_3_6_global`). En la de Shannon, cada
variable `X` es absorbente sólo en su propio monoide. Ahí la entropía es un coborde
(`VigneauxSite.local_coboundary`), pero esos absorbentes no se transportan, y en la red la entropía no es un coborde
(`network_entropy_class_ne_zero`, la mitad fácil del teorema de Vigneaux).

*Resolución.* Un párrafo nuevo en el capítulo 3 lo explica.

## Hallazgos menores

| # | Especialidad | Dónde | Hallazgo | Resolución |
|---|---|---|---|---|
| 6 | aprendizaje automático | capítulo 2, §2.3 | «la versión nítida es una pérdida que se puede entrenar» vendía de más: el flujo de BB que «aumenta la información semántica» no está formalizado, y no hay un teorema de entrenamiento | dice qué hay (una pérdida cuyo signo dice si la capa decide) y qué no |
| 7 | pedagogía | capítulo 2, Lemas 2.6–2.7 | *confluencia* y *divergencia* se refieren a las flechas de la categoría de BB, que van al revés del flujo de los datos | un párrafo lo explica con capas |
| 8 | homotopía | capítulo 2, Thm 2.3 | la condición (1) de Arndt y Kapulkin pide estabilidad bajo cambio de base *a lo largo de una fibración*, no bajo cualquier cambio de base | corregido |
| 9 | lógica | capítulo 3, Lema 3.2 | se citaba `feedforward_global_inf_false`, que es sobre `∧`, sin decir cómo rompe la negación | la cuenta, explícita: la imagen de la negación de «es el primer punto» es todo; la negación de su imagen es vacía |
| 10 | teoría de la información | capítulo 3, (3.24) | «la versión aproximada de BB es la verdad graduada»: es nuestra medida, no una definición de BB | «se mide con» |
| 11 | lógica | apéndices, Prop E.2 | «sin la hipótesis de conmutatividad» confundía, porque la categoría es simétrica. El «caso conmutativo» de BB (p. 138) es que `¬` sea monoidal, es decir, que la mónada `¬¬` sea conmutativa en el sentido de Kock | «sin suponer que `¬` sea monoidal» |
| 12 | lógica | GUÍA §5.9 | «hace falta que `λ` sea un morfismo de álgebras de Heyting»: no hay un teorema que lo exija | «con la hipótesis fuerte, basta además con que `λ` preserve `⇒`» (`Propagation.eq_3_16`) |
| 13 | edición | NOTACION | el tenedor está en la p. 10 de BB, no en la 11 (dos lugares) | corregido |
| 14 | edición | capítulo 1, §1.3 | la topología empieza al final de la p. 11 | «(pp. 11–12)» |
| 15 | edición | RELATO; docs/bb/README | decían 150 y 140 páginas | 139 páginas, más la bibliografía (pp. 140–151) |
| 16 | topos y categorías | capítulo 1, §1.1 | *clásico* también excluye los lazos (BB, p. 8) | completado |
| 17 | formalización | RELATO §8 | «una formalización del capítulo 1 de BB»: desactualizado | una versión formal de cada enunciado numerado, el capítulo 1 en el núcleo y el resto en `BB` |
| 18 | aprendizaje automático | README | «la fusión no sabe nada del dato» vale con ruido uniforme. Con ruido sesgado, la fusión tampoco decide el dato, pero lleva algo de información sobre él | «con ruido uniforme» |

Un hallazgo se retiró al comprobarlo. El RELATO dice que, en una red determinista, la información mutua entre la
entrada y una capa «es constante o infinita». Parecía demasiado fuerte, pero es la frase de Goldfeld y otros (ICML
2019), y la GUÍA §1.5 explica la inyectividad que la sostiene.

## Terminología

El autor señaló «cobordo»: es *coborde*, de *borde*. A partir de ahí se revisó todo el vocabulario contra el uso en
español, con preferencia por el mexicano.

| Decía | Dice | Por qué |
|---|---|---|
| cobordo | coborde | de *borde* (*boundary*): cocadena, cociclo, coborde |
| desdoblamiento universal | despliegue universal | *universal unfolding*; Thom escribe *déploiement*, y así lo traducen las tesis en español |
| complejo de barras | complejo bar | *bar complex*; en español se dice *resolución bar* y *complejo bar* |
| localico | locálico | es esdrújula |
| acíclicidad | aciclicidad | el sustantivo no lleva tilde (el adjetivo sí: *acíclico*) |
| pase hacia adelante | paso hacia adelante | como en el glosario de NOTACION |

El glosario de NOTACION ganó los 22 términos de docs/bb que le faltaban, entre ellos pila, fibración, grupoide,
categoría de modelos, objeto fibrante, despliegue universal, complejo bar, topos locálico, marco, Ω-conjunto,
espectro primo y anillo local.

Queda una pregunta para el autor. Los textos dicen *sobreyectiva* (16 veces). ¿Se cambia a *suprayectiva*, la forma
más usada en los textos mexicanos?

## Lo que pasó la revisión sin cambios

* **Cuentas rehechas a mano.** El contraejemplo de la Prop D.1, que da `−δ₁`. `dd_content`. La ecuación de Shannon
  (3.138). La traslación de Tschirnhaus de (4.27). El discriminante de la cúspide: tres raíces si y sólo si
  `4u³ + 27v² < 0`. En `B₃`, que `a² = b³ = c`, que `⟨a, b ∣ a² = b³⟩` se proyecta sobre `ℤ`, y que `PSL₂(ℤ)`
  tiene abelianizado `ℤ/6`. Los números del laboratorio de la sesión 1: `0.1308 = log 2 − h(1/4)` y `0.2158`. La
  cuenta del teorema del signo (GUÍA §9.3).
* **Cotejado con el texto de BB.** El tenedor (p. 10) y la topología (pp. 11–12). La orientación de los Lemas
  2.6–2.7. El «caso conmutativo» de la p. 138. Y que la p. 19 sólo afirma una dirección del Thm 1.2.
* **Sin observaciones.**
  * El topos de un grupoide es booleano, y sus átomos son las órbitas.
  * El contraejemplo de la Prop 2.1.
  * El Thm 2.2, con la hipótesis que le falta (`F₀ ≠ ∅`).
  * La implicación de los conjuntos inferiores, que hace no trivial el Lema 2.3.
  * `not_strictConcave`, `eq_3_30_false`, `prop_3_4`, `acyclic_of_finite` y `mean_info_eq_entropy`.
  * Hochster y los espacios sobrios, con el orden de Mathlib.
  * Los Ω-conjuntos de Fourman y Scott.
  * La Prop E.2 en conjuntos.
  * `forces_not_mixed` y las 20 cláusulas de `Γ.topos_ia`.
  * La sesión 1 completa.

## ¿Tiene sentido de principio a fin?

Sí. El relato se sostiene en seis pasos, y cada uno descansa en teoremas verificados.

1. **Una red es un orden.** Después de la cirugía de BB en las fusiones, las capas y las tangs forman un orden
   parcial X en el que estar debajo quiere decir «calcularse a partir de». El topos de la red es el de las gavillas
   sobre X (`Sh(C, J) ≃ Sh(X)`). Arriba de todo sólo hay entradas y tangs, y abajo de todo, salidas y puntas.
2. **Con datos, cada punto ve una partición.** Dos muestras son indistinguibles en `y` si le dan la misma actividad.
   Decidir una proposición es que sea función de lo que ve `y`. Lo decidido forma un álgebra booleana que crece
   hacia arriba, y en cada fusión la tang sabe exactamente lo que saben sus puntas juntas.
3. **La lógica del topos es la del orden.** Los valores de verdad son los conjuntos inferiores. El tercero excluido
   falla en cuanto hay dos puntos comparables, y la sombra clásica vive en los puntos minimales.
4. **La información es la versión graduada.** Decidir es tener información completa, la información crece hacia
   arriba y la entropía es un cociclo.
5. **La simetría y el aprendizaje** se leen en la misma familia de particiones. Lo que decide una red equivariante
   es invariante, y hay una pérdida cuyo signo dice si un punto decide.
6. **El resto de BB**, los capítulos 2–4 y los apéndices, está en la biblioteca `BB`. Cada enunciado numerado tiene
   su estado: demostrado, en un modelo, en un caso particular, errata o hipótesis que falta.

Lo que todavía no se une: casi toda la biblioteca `BB` (las pilas, la cohomología, la cúspide) trabaja sin datos. El
puente entre los capítulos 2–4 y una red con muestras sólo está hecho para los grupos (sesión 8), el funcionamiento
semántico y el Thm 2.1 sobre datos. Los problemas abiertos están en la GUÍA §10. Entre ellos: la mitad difícil de
Vigneaux, Ω infinito, el entrenamiento, el adjunto, las pilas sobre datos y el Teorema 1.1 sin congelar.

## Lo que esta revisión no garantiza

* Los «especialistas» son puntos de vista que adoptó Claude, no personas. La revisión cotejó cada afirmación con
  Lean y con BB, y rehízo las cuentas, pero no sustituye la lectura de un especialista. Ésa es la fase F10.
* Lean garantiza los teoremas. Una revisión sólo puede encontrar los lugares donde la prosa dice más que el
  enunciado, o algo distinto. Los cinco hallazgos mayores eran de ese tipo.
* Las demostraciones no se leyeron línea por línea, porque las comprueba Lean. Lo que sí se leyó son los enunciados
  citados.

## Verificación

Con todas las correcciones aplicadas, `bash scripts/verify.sh` termina en `VERIFY: ALL GREEN` (9 min 23 s), y la
mutación detecta los 63 mutantes (2 min 29 s). Las citas siguen al día: 200 nombres del núcleo y 262 de `BB`, todos
existentes, y 147 enunciados citados idénticos a los de la biblioteca.
