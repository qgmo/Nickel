/*
 * Copyright 2027 QGMoe
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * 版权所有 2027 QGMoe
 * 根据Apache许可证第2.0版（“本许可证”）许可；
 * 除非符合本许可证的规定，否则你不得使用此文件。
 * 你可以在此获取本许可证的副本：
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * 除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
 * 没有任何形式的担保或条件，不论明示或默示。
 * 请查阅本许可证了解有关本许可证下许可和限制的具体要求。
 * 中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
 */

package moe.qingu.nickel.neume;

import moe.qingu.nickel.neume.mode.NeumeMode;
import moe.qingu.nickel.text.PlainText;
import moe.qingu.nickel.text.Texts;
import moe.qingu.nickel.util.Either;

import javax.annotation.Nonnull;

public abstract class PrimitiveNeume<SELF extends PrimitiveNeume<SELF>> extends Neume<SELF>{

    private PrimitiveNeume() {}

    @Nonnull
    @Override
    @SuppressWarnings("unchecked")
    public final SELF unnest() {
        return (SELF) this;
    }

    @Nonnull
    @Override
    @SuppressWarnings("unchecked")
    public final Either<SELF, SELF, SELF> prune() {
        return Either.left((SELF) this);
    }

    @Nonnull
    @Override
    public final NeumeForm getForm() {
        return NeumeForm.REDUCED;
    }

    public static final class Closing extends PrimitiveNeume<Closing>{
        public static final @Nonnull PlainText TEXT = Texts.plain("$").toImmutable();
        static final @Nonnull Closing INSTANCE = new Closing();

        private Closing(){}

        @Nonnull
        @Override
        public NeumeMode getMode() {
            return NeumeMode.CLOSING;
        }

        @Override
        public boolean equals(@Nonnull final Object obj) {
            return obj instanceof Closing;
        }

        @Override
        public int hashCode() {
            return 298758959;
        }

        @Nonnull
        @Override
        public PlainText provide() {
            return TEXT;
        }
    }

    public static final class Cutoff extends PrimitiveNeume<Cutoff>{
        public static final @Nonnull PlainText TEXT = Texts.plain("!").toImmutable();
        static final @Nonnull Cutoff INSTANCE = new Cutoff();

        private Cutoff(){}

        @Nonnull
        @Override
        public NeumeMode getMode() {
            return NeumeMode.TERMINAL; // 截止节点有可能兜底。也有可能不兜底，所以不能假定他具有兜底性质
        }

        @Override
        public boolean equals(@Nonnull final Object obj) {
            return obj instanceof Cutoff;
        }

        @Override
        public int hashCode() {
            return -379432365;
        }

        @Nonnull
        @Override
        public PlainText provide() {
            return TEXT;
        }
    }

    public static final class Skip extends PrimitiveNeume<Skip>{
        public static final @Nonnull PlainText TEXT = Texts.plain("<>").toImmutable();
        static final @Nonnull Skip INSTANCE = new Skip();

        private Skip(){}

        @Nonnull
        @Override
        public NeumeMode getMode() {
            return NeumeMode.SKIPPABLE;
        }

        @Override
        public boolean equals(@Nonnull final Object obj) {
            return obj instanceof Skip;
        }

        @Override
        public int hashCode() {
            return 1419761284;
        }

        @Nonnull
        @Override
        public PlainText provide() {
            return TEXT;
        }
    }

    public static final class Mask extends PrimitiveNeume<Mask>{
        public static final @Nonnull PlainText TEXT = Texts.plain("#").toImmutable();
        static final @Nonnull Mask INSTANCE = new Mask();

        private Mask(){}

        @Nonnull
        @Override
        public NeumeMode getMode() {
            return NeumeMode.TERMINAL;
        }

        @Override
        public boolean equals(@Nonnull final Object obj) {
            return obj instanceof Mask;
        }

        @Override
        public int hashCode() {
            return 49102933;
        }

        @Nonnull
        @Override
        public PlainText provide() {
            return TEXT;
        }
    }
}
