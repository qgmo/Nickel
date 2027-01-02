/*
 * Copyright 2025 QiguaiAAAA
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
 * 版权所有 2025 QiguaiAAAA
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

package moe.qingu.nickel.mc.command.node.parameter.nbt;

import moe.qingu.nickel.command.claim.ClaimResult;
import moe.qingu.nickel.command.node.ICommandNode;
import moe.qingu.nickel.command.utils.OptionalMode;
import moe.qingu.nickel.nbt.SNBTReader;
import moe.qingu.nickel.text.i18n.I18nKeys;
import moe.qingu.nickel.command.exception.NickelException;
import moe.qingu.nickel.command.exception.NickelScanEOFSignal;
import moe.qingu.nickel.command.node.parameter.ParameterNode;
import moe.qingu.nickel.nbt.SNBTScanner;
import moe.qingu.nickel.reader.InputReader;
import net.minecraft.nbt.NBTBase;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;

/**
 * @author QGMoe
 */
public class NBTTagNode<S,B> extends ParameterNode<NBTBase,S,B> {

    public NBTTagNode(@Nonnull final String name,
                      @Nonnull final OptionalMode optional,
                      @Nullable final ICommandNode<? super S,? super B> child,
                      @Nullable final String localizedName,
                      @Nullable final String comment) {
        super(name, optional, child, localizedName, comment);
    }

    @Nonnull
    @Override
    public NBTBase parse(@Nonnull final InputReader<? extends S> input) throws NickelException {
        input.skipWhitespaces();
        final SNBTScanner scanner = new SNBTScanner(input);
        final NBTBase value = scanner.readValue('i');
        if(input.canRead() && !Character.isWhitespace(input.peek())) input.panic(input.getCursor(), I18nKeys.Syntax.NO_SPLIT);
        return value;
    }

    @Override
    public void scan(@Nonnull final InputReader<? extends S> input) throws NickelException, NickelScanEOFSignal {
        input.skipWhitespaces();
        final SNBTScanner scanner = new SNBTScanner(input);
        scanner.scanValue();
        if(input.canRead() && !Character.isWhitespace(input.peek())) input.panic(input.getCursor(), I18nKeys.Syntax.NO_SPLIT);
    }

    @Nonnull
    @Override
    public ClaimResult recognise(@Nonnull final InputReader<? extends S> input) {
        input.skipWhitespaces();
        if(!input.canRead()) return ClaimResult.UNKNOWN;
        final int cp = input.read();
        if(cp == '{' || cp == '[' || cp == '"' || cp == '\'') return ClaimResult.YES;
        if(SNBTReader.isAllowedUnquoted(cp)) return ClaimResult.YES;
        return ClaimResult.NO;
    }

    @Nonnull
    @Override
    public Class<NBTBase> getTypeClass() {
        return NBTBase.class;
    }

    @Nonnull
    @Override
    public String getTypeTranslationKey() {
        return "nickel.command.parameter.minecraft.nbt.tag";
    }
}
